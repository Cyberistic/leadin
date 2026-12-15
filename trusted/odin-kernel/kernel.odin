package main

// Complete CIC typechecker, whnf, and definitional equality on compact
// u32-indexed hash-consed DAGs with worker-local scratch arenas and lock-free
// multi-threaded checking.
//
// Fail-closed: every ill-formed term yields an error string, never a guess.
// Recursor rule RHS convention (exporter contract, see parser.odin):
//   RHS binders (outer->inner) are the recursor spine
//   [params..., motives..., minors..., indices..., major] followed by ctor fields.
//   BVar 0 = last field, ..., then BVar(nfields) = major, etc.

import "core:fmt"
import "core:math/big"
import "core:slice"
import "core:strings"
import "core:sync"
import "core:thread"
import "core:time"

KERNEL_STEP_LIMIT :: 20_000_000
KERNEL_DEPTH_LIMIT :: 4096
MAX_SCRATCH_EXPRS :: 512_000
MAX_SCRATCH_FVARS :: 250_000
MAX_BIGNAT_BITS   :: 65536

Kernel :: struct {
	env:              ^Env,
	cached_env_ver:   int,
	base_expr_n:      u32,
	base_level_n:     u32,
	base_lvl_pool_n:  u32,
	base_str_n:       u32,
	base_bignat_n:    u32,

	scratch_exprs:        [dynamic]Expr_Node,
	scratch_levels:       [dynamic]Level_Node,
	scratch_lvl_pool:     [dynamic]LevelId,
	scratch_strs:         [dynamic]string,
	scratch_bignat_limbs: [dynamic]u64,
	scratch_bignats:      [dynamic]BigNat_Slice,
	expr_ht:              Hash_Table_U32,
	level_ht:             Hash_Table_U32,

	local:            Local_Ctx,
	steps:            int,
	depth:            int,
	in_struct_eta:    bool,
	cur_decl:         ^Decl,
	allow_rec_self:   bool,
	dag_seen_gen:     [dynamic]u32,
	dag_gen:          u32,

	infer_cache:      Flat_U32_Map,
	infer_only_cache: Flat_U32_Map,
	whnf_cache:       Flat_U32_Map,
	unfold_cache:     Flat_U32_Map,
	defeq_cache:      Flat_U64_Map,
	subst_memo:       Gen_Subst_Map,
	lift_memo:        Gen_Subst_Map,
}

kernel_new :: proc(env: ^Env) -> ^Kernel {
	k := new(Kernel)
	k.env = env
	k.local = local_ctx_init()
	ht_u32_init(&k.expr_ht, 2048)
	ht_u32_init(&k.level_ht, 256)
	flat_u32_init(&k.infer_cache, 4096)
	flat_u32_init(&k.infer_only_cache, 4096)
	flat_u32_init(&k.whnf_cache, 4096)
	flat_u32_init(&k.unfold_cache, 1024)
	flat_u64_init(&k.defeq_cache, 8192)
	gen_subst_init(&k.subst_memo, 1024)
	gen_subst_init(&k.lift_memo, 512)
	kernel_sync_env(k)
	return k
}

kernel_destroy :: proc(k: ^Kernel) {
	if k == nil { return }
	delete(k.scratch_exprs)
	delete(k.scratch_levels)
	delete(k.scratch_lvl_pool)
	delete(k.scratch_strs)
	delete(k.scratch_bignat_limbs)
	delete(k.scratch_bignats)
	delete(k.dag_seen_gen)
	delete(k.expr_ht.slots)
	delete(k.level_ht.slots)
	delete(k.local.ty)
	delete(k.local.val)
	delete(k.local.active)
	delete(k.local.stack)
	delete(k.infer_cache.entries)
	delete(k.infer_only_cache.entries)
	delete(k.whnf_cache.entries)
	delete(k.unfold_cache.entries)
	delete(k.defeq_cache.entries)
	delete(k.subst_memo.entries)
	delete(k.lift_memo.entries)
	free(k)
}

kernel_reset_scratch :: proc(k: ^Kernel) {
	clear(&k.scratch_exprs)
	clear(&k.scratch_levels)
	clear(&k.scratch_lvl_pool)
	clear(&k.scratch_strs)
	clear(&k.scratch_bignat_limbs)
	clear(&k.scratch_bignats)
	ht_u32_clear(&k.expr_ht)
	ht_u32_clear(&k.level_ht)
	flat_u32_clear(&k.infer_cache)
	flat_u32_clear(&k.infer_only_cache)
	flat_u32_clear(&k.whnf_cache)
	flat_u32_clear(&k.unfold_cache)
	flat_u64_clear(&k.defeq_cache)
	local_ctx_reset(&k.local)
}

kernel_sync_env :: proc(k: ^Kernel) {
	k.cached_env_ver = k.env.ver
	k.base_expr_n = u32(len(k.env.base_exprs))
	k.base_level_n = u32(len(k.env.base_levels))
	k.base_lvl_pool_n = u32(len(k.env.base_lvl_pool))
	k.base_str_n = u32(len(k.env.base_strs))
	k.base_bignat_n = u32(len(k.env.base_bignats))
	for len(k.dag_seen_gen) < int(k.base_expr_n) {
		append(&k.dag_seen_gen, 0)
	}
	kernel_reset_scratch(k)
}

kernel_step :: proc(k: ^Kernel) -> string {
	k.steps += 1
	if k.steps > KERNEL_STEP_LIMIT {
		return "kernel step limit exceeded (possible cyclic/nonterminating term)"
	}
	return ""
}

// ---------- Two-tier accessors ----------

expr_get :: #force_inline proc(k: ^Kernel, id: ExprId) -> Expr_Node {
	idx := u32(id)
	if idx == 0 { return Expr_Node{} }
	if idx < k.base_expr_n {
		return k.env.base_exprs[idx]
	}
	sidx := idx - k.base_expr_n
	if int(sidx) < len(k.scratch_exprs) {
		return k.scratch_exprs[sidx]
	}
	return Expr_Node{}
}

level_get :: #force_inline proc(k: ^Kernel, id: LevelId) -> Level_Node {
	idx := u32(id)
	if idx < k.base_level_n {
		return k.env.base_levels[idx]
	}
	sidx := idx - k.base_level_n
	if int(sidx) < len(k.scratch_levels) {
		return k.scratch_levels[sidx]
	}
	return Level_Node{kind = .Zero}
}

const_lvls_slice :: #force_inline proc(k: ^Kernel, n: Expr_Node) -> []LevelId {
	if n.c == 0 { return nil }
	if n.b < k.base_lvl_pool_n {
		return k.env.base_lvl_pool[int(n.b) : int(n.b + n.c)]
	}
	off := n.b - k.base_lvl_pool_n
	return k.scratch_lvl_pool[int(off) : int(off + n.c)]
}

copy_const_lvls :: proc(k: ^Kernel, n: Expr_Node, buf: []LevelId) -> []LevelId {
	src := const_lvls_slice(k, n)
	if len(src) == 0 { return nil }
	dst := len(src) <= len(buf) ? buf[:len(src)] : make([]LevelId, len(src), context.temp_allocator)
	copy(dst, src)
	return dst
}

litstr_get :: #force_inline proc(k: ^Kernel, idx: u32) -> string {
	if idx < k.base_str_n {
		return k.env.base_strs[idx]
	}
	return k.scratch_strs[idx - k.base_str_n]
}

bignat_limbs_slice :: #force_inline proc(k: ^Kernel, n: Expr_Node) -> []u64 {
	if n.c == 0 { return nil }
	if n.a < k.base_bignat_n {
		sl := k.env.base_bignats[n.a]
		return k.env.base_bignat_limbs[int(sl.off) : int(sl.off + sl.len)]
	}
	sidx := n.a - k.base_bignat_n
	if int(sidx) < len(k.scratch_bignats) {
		sl := k.scratch_bignats[sidx]
		return k.scratch_bignat_limbs[int(sl.off) : int(sl.off + sl.len)]
	}
	return nil
}

copy_bignat_limbs :: proc(k: ^Kernel, n: Expr_Node, buf: []u64) -> []u64 {
	src := bignat_limbs_slice(k, n)
	if len(src) == 0 { return nil }
	dst := len(src) <= len(buf) ? buf[:len(src)] : make([]u64, len(src), context.temp_allocator)
	copy(dst, src)
	return dst
}

// ---------- Debug rendering (used only on error paths) ----------

level_write :: proc(k: ^Kernel, l: LevelId, buf: ^strings.Builder) {
	n := level_get(k, l)
	switch n.kind {
	case .Zero:
		strings.write_string(buf, "0")
	case .Param:
		strings.write_string(buf, env_name_str(k.env, NameId(n.a)))
	case .Succ:
		strings.write_string(buf, "succ(")
		level_write(k, LevelId(n.a), buf)
		strings.write_string(buf, ")")
	case .Max:
		strings.write_string(buf, "max(")
		level_write(k, LevelId(n.a), buf)
		strings.write_string(buf, ",")
		level_write(k, LevelId(n.b), buf)
		strings.write_string(buf, ")")
	case .IMax:
		strings.write_string(buf, "imax(")
		level_write(k, LevelId(n.a), buf)
		strings.write_string(buf, ",")
		level_write(k, LevelId(n.b), buf)
		strings.write_string(buf, ")")
	}
}

expr_write :: proc(k: ^Kernel, id: ExprId, buf: ^strings.Builder, depth: int) {
	if id == EXPR_NIL { strings.write_string(buf, "<nil>"); return }
	if depth > 8 { strings.write_string(buf, "..."); return }
	e := expr_get(k, id)
	switch e.kind {
	case .BVar: fmt.sbprintf(buf, "#%d", e.a)
	case .FVar: fmt.sbprintf(buf, "f%d", e.a)
	case .Sort:
		strings.write_string(buf, "Sort(")
		level_write(k, LevelId(e.a), buf)
		strings.write_string(buf, ")")
	case .Const:
		strings.write_string(buf, env_name_str(k.env, NameId(e.a)))
		lvls := const_lvls_slice(k, e)
		if len(lvls) > 0 {
			strings.write_string(buf, ".{")
			for lv, i in lvls {
				if i > 0 { strings.write_string(buf, ",") }
				level_write(k, lv, buf)
			}
			strings.write_string(buf, "}")
		}
	case .App:
		strings.write_string(buf, "(")
		expr_write(k, ExprId(e.a), buf, depth + 1)
		strings.write_string(buf, " ")
		expr_write(k, ExprId(e.b), buf, depth + 1)
		strings.write_string(buf, ")")
	case .Lam:
		fmt.sbprintf(buf, "(lam %s:", env_name_str(k.env, NameId(e.a)))
		expr_write(k, ExprId(e.b), buf, depth + 1)
		strings.write_string(buf, " => ")
		expr_write(k, ExprId(e.c), buf, depth + 1)
		strings.write_string(buf, ")")
	case .ForallE:
		fmt.sbprintf(buf, "(forall %s:", env_name_str(k.env, NameId(e.a)))
		expr_write(k, ExprId(e.b), buf, depth + 1)
		strings.write_string(buf, " => ")
		expr_write(k, ExprId(e.c), buf, depth + 1)
		strings.write_string(buf, ")")
	case .LetE:
		fmt.sbprintf(buf, "(let %s)", env_name_str(k.env, NameId(e.a)))
	case .Proj:
		fmt.sbprintf(buf, "(%s.%d ", env_name_str(k.env, NameId(e.a)), e.b)
		expr_write(k, ExprId(e.c), buf, depth + 1)
		strings.write_string(buf, ")")
	case .LitNat:
		if e.c == 0 {
			v := u64(e.a) | (u64(e.b) << 32)
			fmt.sbprintf(buf, "%d", v)
		} else {
			limbs := bignat_limbs_slice(k, e)
			strings.write_string(buf, "0x")
			for i := len(limbs) - 1; i >= 0; i -= 1 {
				if i == len(limbs) - 1 {
					fmt.sbprintf(buf, "%x", limbs[i])
				} else {
					fmt.sbprintf(buf, "%016x", limbs[i])
				}
			}
		}
	case .LitStr:
		fmt.sbprintf(buf, "\"%s\"", litstr_get(k, e.a))
	}
}

expr_repr :: proc(k: ^Kernel, id: ExprId) -> string {
	b: strings.Builder
	strings.builder_init(&b, context.temp_allocator)
	expr_write(k, id, &b, 0)
	return strings.to_string(b)
}

// ---------- Worker Level Interning & Equivalence ----------

k_level_grow_ht :: proc(k: ^Kernel) {
	old := k.level_ht.slots
	new_cap := u32(len(old) * 2)
	if new_cap < 256 { new_cap = 256 }
	k.level_ht.slots = make([]HT_U32_Slot, int(new_cap))
	k.level_ht.mask = new_cap - 1
	k.level_ht.count = 0
	for slot in old {
		if slot.id != 0 {
			id := LevelId(slot.id - 1)
			n := level_get(k, id)
			h := level_hash_node(n)
			idx := u32(h) & k.level_ht.mask
			for k.level_ht.slots[idx].id != 0 { idx = (idx + 1) & k.level_ht.mask }
			k.level_ht.slots[idx] = slot
			k.level_ht.count += 1
		}
	}
	delete(old)
}

k_level_intern_raw :: proc(k: ^Kernel, n: Level_Node) -> LevelId {
	if n.kind == .Zero { return LEVEL_ZERO }
	if n.kind == .Succ && n.a == 0 { return LEVEL_ONE }

	all_base := true
	switch n.kind {
	case .Zero, .Param:
	case .Succ:
		all_base = n.a < k.base_level_n
	case .Max, .IMax:
		all_base = n.a < k.base_level_n && n.b < k.base_level_n
	}

	h := level_hash_node(n)
	tag := u32(h >> 32)
	if all_base && len(k.env.base_level_ht.slots) > 0 {
		bidx := u32(h) & k.env.base_level_ht.mask
		for {
			slot := k.env.base_level_ht.slots[bidx]
			if slot.id == 0 { break }
			if slot.tag == tag {
				cand := k.env.base_levels[slot.id - 1]
				if cand.kind == n.kind && cand.a == n.a && cand.b == n.b {
					return LevelId(slot.id - 1)
				}
			}
			bidx = (bidx + 1) & k.env.base_level_ht.mask
		}
	}

	if k.level_ht.count * 10 >= u32(len(k.level_ht.slots)) * 6 {
		k_level_grow_ht(k)
	}
	idx := u32(h) & k.level_ht.mask
	for {
		slot := k.level_ht.slots[idx]
		if slot.id == 0 {
			id := LevelId(k.base_level_n + u32(len(k.scratch_levels)))
			append(&k.scratch_levels, n)
			k.level_ht.slots[idx] = HT_U32_Slot{id = u32(id) + 1, tag = tag}
			k.level_ht.count += 1
			return id
		}
		if slot.tag == tag {
			cand := level_get(k, LevelId(slot.id - 1))
			if cand.kind == n.kind && cand.a == n.a && cand.b == n.b {
				return LevelId(slot.id - 1)
			}
		}
		idx = (idx + 1) & k.level_ht.mask
	}
}

k_level_param :: #force_inline proc(k: ^Kernel, name_id: NameId) -> LevelId {
	return k_level_intern_raw(k, Level_Node{kind = .Param, has_param = true, a = u32(name_id)})
}

k_level_succ :: proc(k: ^Kernel, a: LevelId) -> LevelId {
	na := level_get(k, a)
	if na.kind == .Max {
		return k_level_max(k, k_level_succ(k, LevelId(na.a)), k_level_succ(k, LevelId(na.b)))
	}
	return k_level_intern_raw(k, Level_Node{kind = .Succ, has_param = na.has_param, a = u32(a)})
}

k_flatten_max :: proc(k: ^Kernel, l: LevelId, buf: ^[64]LevelId, count: ^int) {
	n := level_get(k, l)
	if n.kind == .Max {
		k_flatten_max(k, LevelId(n.a), buf, count)
		k_flatten_max(k, LevelId(n.b), buf, count)
	} else if count^ < len(buf) {
		buf[count^] = l
		count^ += 1
	}
}

k_level_numeric_depth :: proc(k: ^Kernel, l: LevelId) -> (u32, bool) {
	cur := l
	depth: u32 = 0
	for {
		n := level_get(k, cur)
		if n.kind == .Zero { return depth, true }
		if n.kind != .Succ { return 0, false }
		depth += 1
		cur = LevelId(n.a)
	}
}

k_level_max :: proc(k: ^Kernel, a, b_: LevelId) -> LevelId {
	if a == LEVEL_ZERO { return b_ }
	if b_ == LEVEL_ZERO { return a }
	if a == b_ { return a }
	buf: [64]LevelId
	cnt := 0
	k_flatten_max(k, a, &buf, &cnt)
	k_flatten_max(k, b_, &buf, &cnt)

	kept: [64]LevelId
	kcnt := 0
	max_num_k: u32 = 0
	max_num_id := LEVEL_ZERO
	for i in 0 ..< cnt {
		p := buf[i]
		if p == LEVEL_ZERO { continue }
		if nk, is_num := k_level_numeric_depth(k, p); is_num {
			if nk > max_num_k {
				max_num_k = nk
				max_num_id = p
			}
			continue
		}
		dup := false
		for j in 0 ..< kcnt {
			if kept[j] == p { dup = true; break }
		}
		if !dup && kcnt < len(kept) {
			kept[kcnt] = p
			kcnt += 1
		}
	}
	if max_num_k > 0 && kcnt < len(kept) {
		kept[kcnt] = max_num_id
		kcnt += 1
	}
	if kcnt == 0 { return LEVEL_ZERO }
	if kcnt == 1 { return kept[0] }
	for i in 1 ..< kcnt {
		j := i
		for j > 0 && u32(kept[j - 1]) > u32(kept[j]) {
			kept[j - 1], kept[j] = kept[j], kept[j - 1]
			j -= 1
		}
	}
	acc := kept[0]
	for i in 1 ..< kcnt {
		na := level_get(k, acc)
		nb := level_get(k, kept[i])
		acc = k_level_intern_raw(k, Level_Node{kind = .Max, has_param = na.has_param || nb.has_param, a = u32(acc), b = u32(kept[i])})
	}
	return acc
}

k_level_imax :: proc(k: ^Kernel, a, b_: LevelId) -> LevelId {
	if b_ == LEVEL_ZERO { return LEVEL_ZERO }
	if a == LEVEL_ZERO || a == LEVEL_ONE { return b_ }
	if a == b_ { return a }
	nb := level_get(k, b_)
	if nb.kind == .Succ { return k_level_max(k, a, b_) }
	na := level_get(k, a)
	return k_level_intern_raw(k, Level_Node{kind = .IMax, has_param = na.has_param || nb.has_param, a = u32(a), b = u32(b_)})
}

level_norm :: proc(k: ^Kernel, l: LevelId) -> LevelId {
	n := level_get(k, l)
	switch n.kind {
	case .Zero, .Param: return l
	case .Succ: return k_level_succ(k, level_norm(k, LevelId(n.a)))
	case .Max: return k_level_max(k, level_norm(k, LevelId(n.a)), level_norm(k, LevelId(n.b)))
	case .IMax: return k_level_imax(k, level_norm(k, LevelId(n.a)), level_norm(k, LevelId(n.b)))
	}
	return l
}

level_leq :: proc(k: ^Kernel, a, b_: LevelId) -> bool {
	if a == b_ || a == LEVEL_ZERO { return true }
	na := level_get(k, a)
	nb := level_get(k, b_)
	if na.kind == .IMax || na.kind == .Max {
		return level_leq(k, LevelId(na.a), b_) && level_leq(k, LevelId(na.b), b_)
	}
	if nb.kind == .IMax || nb.kind == .Max {
		return level_leq(k, a, LevelId(nb.a)) || level_leq(k, a, LevelId(nb.b))
	}
	if nb.kind == .Succ {
		if na.kind == .Succ {
			return level_leq(k, LevelId(na.a), LevelId(nb.a))
		}
		return level_leq(k, a, LevelId(nb.a))
	}
	return false
}

level_equiv :: #force_inline proc(k: ^Kernel, a, b_: LevelId) -> bool {
	if a == b_ { return true }
	na := level_norm(k, a)
	nb := level_norm(k, b_)
	return na == nb || (level_leq(k, na, nb) && level_leq(k, nb, na))
}

k_level_subst_params :: proc(k: ^Kernel, l: LevelId, params: []NameId, lvls: []LevelId) -> LevelId {
	if len(params) == 0 { return l }
	n := level_get(k, l)
	if !n.has_param { return l }
	switch n.kind {
	case .Zero:
		return LEVEL_ZERO
	case .Param:
		pid := NameId(n.a)
		for p, i in params {
			if p == pid && i < len(lvls) { return lvls[i] }
		}
		return l
	case .Succ:
		na := k_level_subst_params(k, LevelId(n.a), params, lvls)
		if na == LevelId(n.a) { return l }
		return k_level_succ(k, na)
	case .Max:
		na := k_level_subst_params(k, LevelId(n.a), params, lvls)
		nb := k_level_subst_params(k, LevelId(n.b), params, lvls)
		if na == LevelId(n.a) && nb == LevelId(n.b) { return l }
		return k_level_max(k, na, nb)
	case .IMax:
		na := k_level_subst_params(k, LevelId(n.a), params, lvls)
		nb := k_level_subst_params(k, LevelId(n.b), params, lvls)
		if na == LevelId(n.a) && nb == LevelId(n.b) { return l }
		return k_level_imax(k, na, nb)
	}
	return LEVEL_ZERO
}

// ---------- Worker Expr Interning ----------

k_expr_grow_ht :: proc(k: ^Kernel) {
	old := k.expr_ht.slots
	new_cap := u32(len(old) * 2)
	if new_cap < 1024 { new_cap = 1024 }
	k.expr_ht.slots = make([]HT_U32_Slot, int(new_cap))
	k.expr_ht.mask = new_cap - 1
	k.expr_ht.count = 0
	for slot in old {
		if slot.id != 0 {
			n := k.scratch_exprs[slot.id - k.base_expr_n]
			lvls := n.kind == .Const ? const_lvls_slice(k, n) : nil
			limbs := (n.kind == .LitNat && n.c != 0) ? bignat_limbs_slice(k, n) : nil
			h := expr_node_hash(n, lvls, limbs)
			idx := u32(h) & k.expr_ht.mask
			for k.expr_ht.slots[idx].id != 0 { idx = (idx + 1) & k.expr_ht.mask }
			k.expr_ht.slots[idx] = slot
			k.expr_ht.count += 1
		}
	}
	delete(old)
}

k_expr_intern :: proc(k: ^Kernel, n_in: Expr_Node, lvls: []LevelId = nil, limbs: []u64 = nil) -> ExprId {
	n := n_in
	all_base := true
	switch n.kind {
	case .BVar, .LitNat:
	case .FVar, .LitStr:
		all_base = false
	case .Sort:
		all_base = n.a < k.base_level_n
	case .Const:
		for lv in lvls {
			if u32(lv) >= k.base_level_n { all_base = false; break }
		}
	case .App:
		all_base = n.a < k.base_expr_n && n.b < k.base_expr_n
	case .Lam, .ForallE:
		all_base = n.b < k.base_expr_n && n.c < k.base_expr_n
	case .LetE:
		all_base = n.b < k.base_expr_n && n.c < k.base_expr_n && n.d < k.base_expr_n
	case .Proj:
		all_base = n.c < k.base_expr_n
	}

	h := expr_node_hash(n, lvls, limbs)
	tag := u32(h >> 32)
	if all_base && len(k.env.base_expr_ht.slots) > 0 {
		bidx := u32(h) & k.env.base_expr_ht.mask
		for {
			slot := k.env.base_expr_ht.slots[bidx]
			if slot.id == 0 { break }
			if slot.tag == tag {
				cand := k.env.base_exprs[slot.id]
				if cand.kind == n.kind {
					cand_lvls := cand.kind == .Const ? base_const_lvls(k.env, cand) : nil
					cand_limbs := (cand.kind == .LitNat && cand.c != 0) ? base_bignat_limbs_of(k.env, cand) : nil
					if expr_node_match(cand, cand_lvls, cand_limbs, n, lvls, limbs) {
						return ExprId(slot.id)
					}
				}
			}
			bidx = (bidx + 1) & k.env.base_expr_ht.mask
		}
	}

	if k.expr_ht.count * 10 >= u32(len(k.expr_ht.slots)) * 6 {
		k_expr_grow_ht(k)
	}
	idx := u32(h) & k.expr_ht.mask
	for {
		slot := k.expr_ht.slots[idx]
		if slot.id == 0 {
			if n.kind == .Const && len(lvls) > 0 {
				n.b = k.base_lvl_pool_n + u32(len(k.scratch_lvl_pool))
				n.c = u32(len(lvls))
				for lv in lvls { append(&k.scratch_lvl_pool, lv) }
			} else if n.kind == .LitNat && n.c != 0 {
				bidx := k.base_bignat_n + u32(len(k.scratch_bignats))
				off := u32(len(k.scratch_bignat_limbs))
				for lm in limbs { append(&k.scratch_bignat_limbs, lm) }
				append(&k.scratch_bignats, BigNat_Slice{off = off, len = u32(len(limbs))})
				n.a = bidx
			}
			id := ExprId(k.base_expr_n + u32(len(k.scratch_exprs)))
			append(&k.scratch_exprs, n)
			k.expr_ht.slots[idx] = HT_U32_Slot{id = u32(id), tag = tag}
			k.expr_ht.count += 1
			return id
		}
		if slot.tag == tag {
			cand := k.scratch_exprs[slot.id - k.base_expr_n]
			if cand.kind == n.kind {
				cand_lvls := cand.kind == .Const ? const_lvls_slice(k, cand) : nil
				cand_limbs := (cand.kind == .LitNat && cand.c != 0) ? bignat_limbs_slice(k, cand) : nil
				if expr_node_match(cand, cand_lvls, cand_limbs, n, lvls, limbs) {
					return ExprId(slot.id)
				}
			}
		}
		idx = (idx + 1) & k.expr_ht.mask
	}
}

k_mk_bvar :: #force_inline proc(k: ^Kernel, bidx: u32) -> ExprId {
	return k_expr_intern(k, Expr_Node{kind = .BVar, loose_bvar_range = bidx + 1, a = bidx})
}

k_mk_fvar :: #force_inline proc(k: ^Kernel, fid: u32) -> ExprId {
	return k_expr_intern(k, Expr_Node{kind = .FVar, flags = {.Has_FVar}, a = fid})
}

k_mk_sort :: #force_inline proc(k: ^Kernel, l: LevelId) -> ExprId {
	ln := level_get(k, l)
	fl: Expr_Flags = ln.has_param ? {.Has_Univ_Param} : {}
	return k_expr_intern(k, Expr_Node{kind = .Sort, flags = fl, a = u32(l)})
}

k_mk_const :: proc(k: ^Kernel, name_id: NameId, lvls: []LevelId = nil) -> ExprId {
	fl: Expr_Flags
	for lv in lvls {
		if level_get(k, lv).has_param { fl += {.Has_Univ_Param} }
	}
	return k_expr_intern(k, Expr_Node{kind = .Const, flags = fl, a = u32(name_id)}, lvls)
}

k_mk_app :: #force_inline proc(k: ^Kernel, fn, arg: ExprId) -> ExprId {
	nf := expr_get(k, fn)
	na := expr_get(k, arg)
	lbr := nf.loose_bvar_range > na.loose_bvar_range ? nf.loose_bvar_range : na.loose_bvar_range
	return k_expr_intern(k, Expr_Node{kind = .App, flags = nf.flags | na.flags, loose_bvar_range = lbr, a = u32(fn), b = u32(arg)})
}

k_mk_lam :: proc(k: ^Kernel, name_id: NameId, dom, body: ExprId, info: u8 = 0) -> ExprId {
	nd := expr_get(k, dom)
	nb := expr_get(k, body)
	bl := nb.loose_bvar_range > 0 ? nb.loose_bvar_range - 1 : 0
	lbr := nd.loose_bvar_range > bl ? nd.loose_bvar_range : bl
	return k_expr_intern(k, Expr_Node{kind = .Lam, flags = nd.flags | nb.flags, binder_info = info, loose_bvar_range = lbr, a = u32(name_id), b = u32(dom), c = u32(body)})
}

k_mk_forall :: proc(k: ^Kernel, name_id: NameId, dom, body: ExprId, info: u8 = 0) -> ExprId {
	nd := expr_get(k, dom)
	nb := expr_get(k, body)
	bl := nb.loose_bvar_range > 0 ? nb.loose_bvar_range - 1 : 0
	lbr := nd.loose_bvar_range > bl ? nd.loose_bvar_range : bl
	return k_expr_intern(k, Expr_Node{kind = .ForallE, flags = nd.flags | nb.flags, binder_info = info, loose_bvar_range = lbr, a = u32(name_id), b = u32(dom), c = u32(body)})
}

k_mk_let :: proc(k: ^Kernel, name_id: NameId, ty, val, body: ExprId) -> ExprId {
	nt := expr_get(k, ty)
	nv := expr_get(k, val)
	nb := expr_get(k, body)
	bl := nb.loose_bvar_range > 0 ? nb.loose_bvar_range - 1 : 0
	lbr := nt.loose_bvar_range > nv.loose_bvar_range ? nt.loose_bvar_range : nv.loose_bvar_range
	if bl > lbr { lbr = bl }
	return k_expr_intern(k, Expr_Node{kind = .LetE, flags = nt.flags | nv.flags | nb.flags, loose_bvar_range = lbr, a = u32(name_id), b = u32(ty), c = u32(val), d = u32(body)})
}

k_mk_proj :: #force_inline proc(k: ^Kernel, struct_id: NameId, idx: u32, s: ExprId) -> ExprId {
	ns := expr_get(k, s)
	return k_expr_intern(k, Expr_Node{kind = .Proj, flags = ns.flags, loose_bvar_range = ns.loose_bvar_range, a = u32(struct_id), b = idx, c = u32(s)})
}

k_mk_litnat :: #force_inline proc(k: ^Kernel, v: u64) -> ExprId {
	return k_expr_intern(k, Expr_Node{kind = .LitNat, a = u32(v & 0xFFFF_FFFF), b = u32(v >> 32)})
}

k_mk_litnat_limbs :: proc(k: ^Kernel, limbs: []u64) -> ExprId {
	n := len(limbs)
	for n > 0 && limbs[n - 1] == 0 { n -= 1 }
	if n == 0 { return k_mk_litnat(k, 0) }
	if n == 1 { return k_mk_litnat(k, limbs[0]) }
	return k_expr_intern(k, Expr_Node{kind = .LitNat, c = 1}, nil, limbs[:n])
}

k_app_spine :: proc(k: ^Kernel, head: ExprId, args: []ExprId) -> ExprId {
	out := head
	for a in args { out = k_mk_app(k, out, a) }
	return out
}

k_litstr_to_expr :: proc(k: ^Kernel, s: string) -> (ExprId, bool) {
	ids := &k.env.ids
	if _, ok := env_get_id(k.env, ids.str_ofList); !ok { return EXPR_NIL, false }
	if _, ok := env_get_id(k.env, ids.char_type); !ok { return EXPR_NIL, false }
	if _, ok := env_get_id(k.env, ids.char_ofNat); !ok { return EXPR_NIL, false }
	if _, ok := env_get_id(k.env, ids.list_nil); !ok { return EXPR_NIL, false }
	if _, ok := env_get_id(k.env, ids.list_cons); !ok { return EXPR_NIL, false }

	char_ty := k_mk_const(k, ids.char_type)
	char_ofnat := k_mk_const(k, ids.char_ofNat)
	list_cons := k_mk_const(k, ids.list_cons, []LevelId{LEVEL_ONE})
	cur := k_mk_app(k, k_mk_const(k, ids.list_nil, []LevelId{LEVEL_ONE}), char_ty)

	runes: [dynamic]rune
	runes.allocator = context.temp_allocator
	for r in s {
		append(&runes, r)
	}
	for i := len(runes) - 1; i >= 0; i -= 1 {
		ch := k_mk_app(k, char_ofnat, k_mk_litnat(k, u64(u32(runes[i]))))
		cur = k_app_spine(k, list_cons, []ExprId{char_ty, ch, cur})
	}
	return k_mk_app(k, k_mk_const(k, ids.str_ofList), cur), true
}

// Stack-buffered spine collector (zero heap alloc for <= 64 args).
collect_spine :: proc(k: ^Kernel, e: ExprId, buf: []ExprId) -> (head: ExprId, args: []ExprId) {
	cur := e
	count := 0
	for cur != EXPR_NIL {
		n := expr_get(k, cur)
		if n.kind != .App { break }
		count += 1
		cur = ExprId(n.a)
	}
	if count == 0 { return e, nil }
	out: []ExprId
	if count <= len(buf) {
		out = buf[:count]
	} else {
		out = make([]ExprId, count, context.temp_allocator)
	}
	cur = e
	for i := count - 1; i >= 0; i -= 1 {
		n := expr_get(k, cur)
		out[i] = ExprId(n.b)
		cur = ExprId(n.a)
	}
	return cur, out
}

// ---------- DAG-Preserving Substitution ----------

pack_u32_pair :: #force_inline proc(a, b: u32) -> u64 {
	return u64(a) | (u64(b) << 32)
}

lift_expr :: proc(k: ^Kernel, e: ExprId, amt: u32) -> ExprId {
	if e == EXPR_NIL || amt == 0 { return e }
	if expr_get(k, e).loose_bvar_range == 0 { return e }
	gen_subst_clear(&k.lift_memo)
	return lift_rec(k, e, amt, 0)
}

lift_rec :: proc(k: ^Kernel, e: ExprId, amt: u32, depth: u32) -> ExprId {
	if e == EXPR_NIL { return EXPR_NIL }
	n := expr_get(k, e)
	if n.loose_bvar_range <= depth { return e }
	mkey := pack_u32_pair(u32(e), depth)
	if cached, hit := gen_subst_get(&k.lift_memo, mkey); hit { return cached }
	res := e
	switch n.kind {
	case .BVar:
		res = k_mk_bvar(k, n.a + amt)
	case .App:
		nf := lift_rec(k, ExprId(n.a), amt, depth)
		na := lift_rec(k, ExprId(n.b), amt, depth)
		if nf != ExprId(n.a) || na != ExprId(n.b) { res = k_mk_app(k, nf, na) }
	case .Lam:
		nd := lift_rec(k, ExprId(n.b), amt, depth)
		nb := lift_rec(k, ExprId(n.c), amt, depth + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_lam(k, NameId(n.a), nd, nb, n.binder_info) }
	case .ForallE:
		nd := lift_rec(k, ExprId(n.b), amt, depth)
		nb := lift_rec(k, ExprId(n.c), amt, depth + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_forall(k, NameId(n.a), nd, nb, n.binder_info) }
	case .LetE:
		nt := lift_rec(k, ExprId(n.b), amt, depth)
		nv := lift_rec(k, ExprId(n.c), amt, depth)
		nb := lift_rec(k, ExprId(n.d), amt, depth + 1)
		if nt != ExprId(n.b) || nv != ExprId(n.c) || nb != ExprId(n.d) { res = k_mk_let(k, NameId(n.a), nt, nv, nb) }
	case .Proj:
		ns := lift_rec(k, ExprId(n.c), amt, depth)
		if ns != ExprId(n.c) { res = k_mk_proj(k, NameId(n.a), n.b, ns) }
	case .FVar, .Sort, .Const, .LitNat, .LitStr:
	}
	gen_subst_put(&k.lift_memo, mkey, res)
	return res
}

instantiate :: proc(k: ^Kernel, e: ExprId, arg: ExprId) -> ExprId {
	if e == EXPR_NIL { return EXPR_NIL }
	if expr_get(k, e).loose_bvar_range == 0 { return e }
	gen_subst_clear(&k.subst_memo)
	return instantiate_rec(k, e, arg, 0)
}

instantiate_rec :: proc(k: ^Kernel, e: ExprId, arg: ExprId, lift: u32) -> ExprId {
	if e == EXPR_NIL { return EXPR_NIL }
	n := expr_get(k, e)
	if n.loose_bvar_range <= lift { return e }
	if n.kind == .BVar {
		if n.a == lift {
			return lift == 0 ? arg : lift_expr(k, arg, lift)
		}
		return k_mk_bvar(k, n.a - 1)
	}
	mkey := pack_u32_pair(u32(e), lift)
	if cached, hit := gen_subst_get(&k.subst_memo, mkey); hit { return cached }
	res := e
	switch n.kind {
	case .BVar:
	case .App:
		nf := instantiate_rec(k, ExprId(n.a), arg, lift)
		na := instantiate_rec(k, ExprId(n.b), arg, lift)
		if nf != ExprId(n.a) || na != ExprId(n.b) { res = k_mk_app(k, nf, na) }
	case .Lam:
		nd := instantiate_rec(k, ExprId(n.b), arg, lift)
		nb := instantiate_rec(k, ExprId(n.c), arg, lift + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_lam(k, NameId(n.a), nd, nb, n.binder_info) }
	case .ForallE:
		nd := instantiate_rec(k, ExprId(n.b), arg, lift)
		nb := instantiate_rec(k, ExprId(n.c), arg, lift + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_forall(k, NameId(n.a), nd, nb, n.binder_info) }
	case .LetE:
		nt := instantiate_rec(k, ExprId(n.b), arg, lift)
		nv := instantiate_rec(k, ExprId(n.c), arg, lift)
		nb := instantiate_rec(k, ExprId(n.d), arg, lift + 1)
		if nt != ExprId(n.b) || nv != ExprId(n.c) || nb != ExprId(n.d) { res = k_mk_let(k, NameId(n.a), nt, nv, nb) }
	case .Proj:
		ns := instantiate_rec(k, ExprId(n.c), arg, lift)
		if ns != ExprId(n.c) { res = k_mk_proj(k, NameId(n.a), n.b, ns) }
	case .FVar, .Sort, .Const, .LitNat, .LitStr:
	}
	gen_subst_put(&k.subst_memo, mkey, res)
	return res
}

// Simultaneous multi-beta instantiation: args[0] replaces outermost binder (BVar(n-1)),
// args[n-1] replaces innermost binder (BVar(0)).
instantiate_rev :: proc(k: ^Kernel, e: ExprId, args: []ExprId) -> ExprId {
	if len(args) == 0 || e == EXPR_NIL { return e }
	if len(args) == 1 { return instantiate(k, e, args[0]) }
	if expr_get(k, e).loose_bvar_range == 0 { return e }
	gen_subst_clear(&k.subst_memo)
	return instantiate_rev_rec(k, e, args, 0)
}

instantiate_rev_rec :: proc(k: ^Kernel, e: ExprId, args: []ExprId, lift: u32) -> ExprId {
	if e == EXPR_NIL { return EXPR_NIL }
	n := expr_get(k, e)
	if n.loose_bvar_range <= lift { return e }
	cnt := u32(len(args))
	if n.kind == .BVar {
		eff := n.a - lift
		if eff < cnt {
			a := args[cnt - 1 - eff]
			return lift == 0 ? a : lift_expr(k, a, lift)
		}
		return k_mk_bvar(k, n.a - cnt)
	}
	mkey := pack_u32_pair(u32(e), lift)
	if cached, hit := gen_subst_get(&k.subst_memo, mkey); hit { return cached }
	res := e
	switch n.kind {
	case .BVar:
	case .App:
		nf := instantiate_rev_rec(k, ExprId(n.a), args, lift)
		na := instantiate_rev_rec(k, ExprId(n.b), args, lift)
		if nf != ExprId(n.a) || na != ExprId(n.b) { res = k_mk_app(k, nf, na) }
	case .Lam:
		nd := instantiate_rev_rec(k, ExprId(n.b), args, lift)
		nb := instantiate_rev_rec(k, ExprId(n.c), args, lift + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_lam(k, NameId(n.a), nd, nb, n.binder_info) }
	case .ForallE:
		nd := instantiate_rev_rec(k, ExprId(n.b), args, lift)
		nb := instantiate_rev_rec(k, ExprId(n.c), args, lift + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_forall(k, NameId(n.a), nd, nb, n.binder_info) }
	case .LetE:
		nt := instantiate_rev_rec(k, ExprId(n.b), args, lift)
		nv := instantiate_rev_rec(k, ExprId(n.c), args, lift)
		nb := instantiate_rev_rec(k, ExprId(n.d), args, lift + 1)
		if nt != ExprId(n.b) || nv != ExprId(n.c) || nb != ExprId(n.d) { res = k_mk_let(k, NameId(n.a), nt, nv, nb) }
	case .Proj:
		ns := instantiate_rev_rec(k, ExprId(n.c), args, lift)
		if ns != ExprId(n.c) { res = k_mk_proj(k, NameId(n.a), n.b, ns) }
	case .FVar, .Sort, .Const, .LitNat, .LitStr:
	}
	gen_subst_put(&k.subst_memo, mkey, res)
	return res
}

abstract_fvar :: proc(k: ^Kernel, e: ExprId, fid: u32) -> ExprId {
	if e == EXPR_NIL { return EXPR_NIL }
	if .Has_FVar not_in expr_get(k, e).flags { return e }
	gen_subst_clear(&k.subst_memo)
	return abstract_rec(k, e, fid, 0)
}

abstract_rec :: proc(k: ^Kernel, e: ExprId, fid: u32, depth: u32) -> ExprId {
	if e == EXPR_NIL { return EXPR_NIL }
	n := expr_get(k, e)
	if .Has_FVar not_in n.flags { return e }
	mkey := pack_u32_pair(u32(e), depth)
	if cached, hit := gen_subst_get(&k.subst_memo, mkey); hit { return cached }
	res := e
	switch n.kind {
	case .FVar:
		if n.a == fid { res = k_mk_bvar(k, depth) }
	case .App:
		nf := abstract_rec(k, ExprId(n.a), fid, depth)
		na := abstract_rec(k, ExprId(n.b), fid, depth)
		if nf != ExprId(n.a) || na != ExprId(n.b) { res = k_mk_app(k, nf, na) }
	case .Lam:
		nd := abstract_rec(k, ExprId(n.b), fid, depth)
		nb := abstract_rec(k, ExprId(n.c), fid, depth + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_lam(k, NameId(n.a), nd, nb, n.binder_info) }
	case .ForallE:
		nd := abstract_rec(k, ExprId(n.b), fid, depth)
		nb := abstract_rec(k, ExprId(n.c), fid, depth + 1)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_forall(k, NameId(n.a), nd, nb, n.binder_info) }
	case .LetE:
		nt := abstract_rec(k, ExprId(n.b), fid, depth)
		nv := abstract_rec(k, ExprId(n.c), fid, depth)
		nb := abstract_rec(k, ExprId(n.d), fid, depth + 1)
		if nt != ExprId(n.b) || nv != ExprId(n.c) || nb != ExprId(n.d) { res = k_mk_let(k, NameId(n.a), nt, nv, nb) }
	case .Proj:
		ns := abstract_rec(k, ExprId(n.c), fid, depth)
		if ns != ExprId(n.c) { res = k_mk_proj(k, NameId(n.a), n.b, ns) }
	case .BVar, .Sort, .Const, .LitNat, .LitStr:
	}
	gen_subst_put(&k.subst_memo, mkey, res)
	return res
}

instantiate_level_params :: proc(k: ^Kernel, e: ExprId, params: []NameId, lvls: []LevelId) -> ExprId {
	if e == EXPR_NIL || len(params) == 0 { return e }
	if .Has_Univ_Param not_in expr_get(k, e).flags { return e }
	gen_subst_clear(&k.subst_memo)
	return instantiate_lvl_rec(k, e, params, lvls)
}

instantiate_lvl_rec :: proc(k: ^Kernel, e: ExprId, params: []NameId, lvls: []LevelId) -> ExprId {
	if e == EXPR_NIL { return EXPR_NIL }
	n := expr_get(k, e)
	if .Has_Univ_Param not_in n.flags { return e }
	mkey := u64(e)
	if cached, hit := gen_subst_get(&k.subst_memo, mkey); hit { return cached }
	res := e
	switch n.kind {
	case .Sort:
		nl := k_level_subst_params(k, LevelId(n.a), params, lvls)
		if nl != LevelId(n.a) { res = k_mk_sort(k, nl) }
	case .Const:
		old_lvls := const_lvls_slice(k, n)
		if len(old_lvls) > 0 {
			buf: [16]LevelId
			new_lvls := len(old_lvls) <= len(buf) ? buf[:len(old_lvls)] : make([]LevelId, len(old_lvls), context.temp_allocator)
			changed := false
			for lv, i in old_lvls {
				nl := k_level_subst_params(k, lv, params, lvls)
				new_lvls[i] = nl
				if nl != lv { changed = true }
			}
			if changed { res = k_mk_const(k, NameId(n.a), new_lvls) }
		}
	case .App:
		nf := instantiate_lvl_rec(k, ExprId(n.a), params, lvls)
		na := instantiate_lvl_rec(k, ExprId(n.b), params, lvls)
		if nf != ExprId(n.a) || na != ExprId(n.b) { res = k_mk_app(k, nf, na) }
	case .Lam:
		nd := instantiate_lvl_rec(k, ExprId(n.b), params, lvls)
		nb := instantiate_lvl_rec(k, ExprId(n.c), params, lvls)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_lam(k, NameId(n.a), nd, nb, n.binder_info) }
	case .ForallE:
		nd := instantiate_lvl_rec(k, ExprId(n.b), params, lvls)
		nb := instantiate_lvl_rec(k, ExprId(n.c), params, lvls)
		if nd != ExprId(n.b) || nb != ExprId(n.c) { res = k_mk_forall(k, NameId(n.a), nd, nb, n.binder_info) }
	case .LetE:
		nt := instantiate_lvl_rec(k, ExprId(n.b), params, lvls)
		nv := instantiate_lvl_rec(k, ExprId(n.c), params, lvls)
		nb := instantiate_lvl_rec(k, ExprId(n.d), params, lvls)
		if nt != ExprId(n.b) || nv != ExprId(n.c) || nb != ExprId(n.d) { res = k_mk_let(k, NameId(n.a), nt, nv, nb) }
	case .Proj:
		ns := instantiate_lvl_rec(k, ExprId(n.c), params, lvls)
		if ns != ExprId(n.c) { res = k_mk_proj(k, NameId(n.a), n.b, ns) }
	case .BVar, .FVar, .LitNat, .LitStr:
	}
	gen_subst_put(&k.subst_memo, mkey, res)
	return res
}

instantiate_rec_rhs :: proc(k: ^Kernel, e: ExprId, spine: []ExprId, fields: []ExprId) -> (ExprId, string) {
	if e == EXPR_NIL { return EXPR_NIL, "recursor rule rhs is nil" }
	if expr_get(k, e).loose_bvar_range == 0 { return e, "" }
	gen_subst_clear(&k.subst_memo)
	return instantiate_rec_rhs_rec(k, e, spine, fields, 0)
}

instantiate_rec_rhs_rec :: proc(k: ^Kernel, e: ExprId, spine: []ExprId, fields: []ExprId, lift: u32) -> (ExprId, string) {
	if e == EXPR_NIL { return EXPR_NIL, "recursor rule rhs is nil" }
	n := expr_get(k, e)
	if n.loose_bvar_range <= lift { return e, "" }
	mkey := pack_u32_pair(u32(e), lift)
	if cached, hit := gen_subst_get(&k.subst_memo, mkey); hit { return cached, "" }
	res := e
	switch n.kind {
	case .BVar:
		eff := int(n.a) - int(lift)
		if eff < 0 { return e, "" }
		if eff < len(fields) {
			res = lift_expr(k, fields[len(fields) - 1 - eff], lift)
		} else {
			si := eff - len(fields)
			if si < len(spine) {
				res = lift_expr(k, spine[len(spine) - 1 - si], lift)
			} else {
				return EXPR_NIL, fmt.tprintf("recursor rule rhs: unbound variable #%d", n.a)
			}
		}
	case .App:
		f1, e1 := instantiate_rec_rhs_rec(k, ExprId(n.a), spine, fields, lift)
		if e1 != "" { return EXPR_NIL, e1 }
		a1, e2 := instantiate_rec_rhs_rec(k, ExprId(n.b), spine, fields, lift)
		if e2 != "" { return EXPR_NIL, e2 }
		if f1 != ExprId(n.a) || a1 != ExprId(n.b) { res = k_mk_app(k, f1, a1) }
	case .Lam:
		d1, e1 := instantiate_rec_rhs_rec(k, ExprId(n.b), spine, fields, lift)
		if e1 != "" { return EXPR_NIL, e1 }
		b1, e2 := instantiate_rec_rhs_rec(k, ExprId(n.c), spine, fields, lift + 1)
		if e2 != "" { return EXPR_NIL, e2 }
		if d1 != ExprId(n.b) || b1 != ExprId(n.c) { res = k_mk_lam(k, NameId(n.a), d1, b1, n.binder_info) }
	case .ForallE:
		d1, e1 := instantiate_rec_rhs_rec(k, ExprId(n.b), spine, fields, lift)
		if e1 != "" { return EXPR_NIL, e1 }
		b1, e2 := instantiate_rec_rhs_rec(k, ExprId(n.c), spine, fields, lift + 1)
		if e2 != "" { return EXPR_NIL, e2 }
		if d1 != ExprId(n.b) || b1 != ExprId(n.c) { res = k_mk_forall(k, NameId(n.a), d1, b1, n.binder_info) }
	case .LetE:
		t1, e1 := instantiate_rec_rhs_rec(k, ExprId(n.b), spine, fields, lift)
		if e1 != "" { return EXPR_NIL, e1 }
		v1, e2 := instantiate_rec_rhs_rec(k, ExprId(n.c), spine, fields, lift)
		if e2 != "" { return EXPR_NIL, e2 }
		b1, e3 := instantiate_rec_rhs_rec(k, ExprId(n.d), spine, fields, lift + 1)
		if e3 != "" { return EXPR_NIL, e3 }
		if t1 != ExprId(n.b) || v1 != ExprId(n.c) || b1 != ExprId(n.d) { res = k_mk_let(k, NameId(n.a), t1, v1, b1) }
	case .Proj:
		a1, e1 := instantiate_rec_rhs_rec(k, ExprId(n.c), spine, fields, lift)
		if e1 != "" { return EXPR_NIL, e1 }
		if a1 != ExprId(n.c) { res = k_mk_proj(k, NameId(n.a), n.b, a1) }
	case .FVar, .Sort, .Const, .LitNat, .LitStr:
	}
	gen_subst_put(&k.subst_memo, mkey, res)
	return res, ""
}

// ---------- whnf ----------

is_nat_binop_id :: #force_inline proc(ids: ^Builtin_Ids, cid: NameId) -> bool {
	return cid == ids.nat_add || cid == ids.nat_mul || cid == ids.nat_sub ||
		cid == ids.nat_div || cid == ids.nat_mod || cid == ids.nat_pow ||
		cid == ids.nat_land || cid == ids.nat_lor || cid == ids.nat_xor ||
		cid == ids.nat_shiftLeft || cid == ids.nat_shiftRight
}

Nat_Val :: struct {
	is_big: bool,
	small:  u64,
	limbs:  []u64,
}

nat_val_from_limbs_trim :: proc(limbs: []u64) -> Nat_Val {
	n := len(limbs)
	for n > 0 && limbs[n - 1] == 0 { n -= 1 }
	if n == 0 { return Nat_Val{} }
	if n == 1 { return Nat_Val{small = limbs[0]} }
	out := make([]u64, n, context.temp_allocator)
	copy(out, limbs[:n])
	return Nat_Val{is_big = true, limbs = out}
}

nat_val_from_expr_node :: proc(k: ^Kernel, n: Expr_Node) -> Nat_Val {
	if n.c == 0 {
		return Nat_Val{small = u64(n.a) | (u64(n.b) << 32)}
	}
	return nat_val_from_limbs_trim(bignat_limbs_slice(k, n))
}

k_mk_nat_val :: #force_inline proc(k: ^Kernel, v: Nat_Val) -> ExprId {
	if !v.is_big { return k_mk_litnat(k, v.small) }
	return k_mk_litnat_limbs(k, v.limbs)
}

nat_val_is_zero :: #force_inline proc(v: Nat_Val) -> bool {
	return !v.is_big && v.small == 0
}

nat_val_eq :: proc(a, b: Nat_Val) -> bool {
	if a.is_big != b.is_big { return false }
	if !a.is_big { return a.small == b.small }
	if len(a.limbs) != len(b.limbs) { return false }
	for i in 0 ..< len(a.limbs) {
		if a.limbs[i] != b.limbs[i] { return false }
	}
	return true
}

nat_val_cmp :: proc(a, b: Nat_Val) -> int {
	if !a.is_big && !b.is_big {
		if a.small < b.small { return -1 }
		if a.small > b.small { return 1 }
		return 0
	}
	if !a.is_big { return -1 }
	if !b.is_big { return 1 }
	if len(a.limbs) != len(b.limbs) {
		return len(a.limbs) < len(b.limbs) ? -1 : 1
	}
	for i := len(a.limbs) - 1; i >= 0; i -= 1 {
		if a.limbs[i] != b.limbs[i] {
			return a.limbs[i] < b.limbs[i] ? -1 : 1
		}
	}
	return 0
}

nat_val_bitlen :: proc(v: Nat_Val) -> int {
	top: u64
	base_bits := 0
	if !v.is_big {
		top = v.small
	} else {
		n := len(v.limbs)
		if n == 0 { return 0 }
		top = v.limbs[n - 1]
		base_bits = (n - 1) * 64
	}
	b := 0
	for top != 0 {
		b += 1
		top >>= 1
	}
	return base_bits + b
}

nat_val_add_one :: proc(v: Nat_Val) -> (Nat_Val, bool) {
	if !v.is_big {
		if v.small < max(u64) { return Nat_Val{small = v.small + 1}, true }
		out := make([]u64, 2, context.temp_allocator)
		out[0] = 0
		out[1] = 1
		return Nat_Val{is_big = true, limbs = out}, true
	}
	out := make([]u64, len(v.limbs), context.temp_allocator)
	copy(out, v.limbs)
	for i in 0 ..< len(out) {
		out[i] += 1
		if out[i] != 0 { return Nat_Val{is_big = true, limbs = out}, true }
	}
	if len(v.limbs) * 64 >= MAX_BIGNAT_BITS { return {}, false }
	out2 := make([]u64, len(v.limbs) + 1, context.temp_allocator)
	out2[len(v.limbs)] = 1
	return Nat_Val{is_big = true, limbs = out2}, true
}

nat_val_sub_one :: proc(v: Nat_Val) -> Nat_Val {
	if !v.is_big {
		return Nat_Val{small = v.small > 0 ? v.small - 1 : 0}
	}
	out := make([]u64, len(v.limbs), context.temp_allocator)
	copy(out, v.limbs)
	for i in 0 ..< len(out) {
		if out[i] != 0 {
			out[i] -= 1
			break
		}
		out[i] = max(u64)
	}
	return nat_val_from_limbs_trim(out)
}

nat_val_limbs :: #force_inline proc(v: Nat_Val, single_buf: ^[1]u64) -> []u64 {
	if !v.is_big {
		if v.small == 0 { return nil }
		single_buf[0] = v.small
		return single_buf[:]
	}
	return v.limbs
}

nat_val_bitop :: proc(a, b: Nat_Val, op: int) -> Nat_Val {
	if !a.is_big && !b.is_big {
		switch op {
		case 0: return Nat_Val{small = a.small & b.small}
		case 1: return Nat_Val{small = a.small | b.small}
		case 2: return Nat_Val{small = a.small ~ b.small}
		}
	}
	sa, sb: [1]u64
	la := nat_val_limbs(a, &sa)
	lb := nat_val_limbs(b, &sb)
	n := op == 0 ? min(len(la), len(lb)) : max(len(la), len(lb))
	if n == 0 { return Nat_Val{} }
	out := make([]u64, n, context.temp_allocator)
	for i in 0 ..< n {
		va := i < len(la) ? la[i] : 0
		vb := i < len(lb) ? lb[i] : 0
		switch op {
		case 0: out[i] = va & vb
		case 1: out[i] = va | vb
		case 2: out[i] = va ~ vb
		}
	}
	return nat_val_from_limbs_trim(out)
}

nat_val_shr :: proc(a, b: Nat_Val) -> Nat_Val {
	if nat_val_is_zero(a) || b.is_big { return Nat_Val{} }
	if !a.is_big {
		if b.small >= 64 { return Nat_Val{} }
		return Nat_Val{small = a.small >> uint(b.small)}
	}
	total_bits := u64(len(a.limbs)) * 64
	if b.small >= total_bits { return Nat_Val{} }
	wshift := int(b.small / 64)
	bshift := uint(b.small % 64)
	n := len(a.limbs) - wshift
	out := make([]u64, n, context.temp_allocator)
	for i in 0 ..< n {
		lo := a.limbs[i + wshift] >> bshift
		hi: u64 = 0
		if bshift != 0 && i + wshift + 1 < len(a.limbs) {
			hi = a.limbs[i + wshift + 1] << (64 - bshift)
		}
		out[i] = lo | hi
	}
	return nat_val_from_limbs_trim(out)
}

nat_val_to_big :: proc(v: Nat_Val, x: ^big.Int) -> bool {
	if !v.is_big {
		return big.int_set_from_integer(x, v.small, false) == nil
	}
	buf := make([]u8, len(v.limbs) * 8, context.temp_allocator)
	for l, li in v.limbs {
		base := li * 8
		for bi in 0 ..< 8 {
			buf[base + bi] = u8(l >> uint(bi * 8))
		}
	}
	return big.int_from_bytes_little(x, buf, false) == nil
}

big_to_nat_val :: proc(x: ^big.Int) -> (Nat_Val, bool) {
	sz, serr := big.int_to_bytes_size(x, false)
	if serr != nil { return {}, false }
	if sz == 0 { return Nat_Val{}, true }
	if sz * 8 > MAX_BIGNAT_BITS { return {}, false }
	nlimbs := (sz + 7) / 8
	buf := make([]u8, nlimbs * 8, context.temp_allocator)
	if big.int_to_bytes_little(x, buf[:sz], false) != nil { return {}, false }
	limbs := make([]u64, nlimbs, context.temp_allocator)
	for i in 0 ..< nlimbs {
		v: u64 = 0
		base := i * 8
		for bi in 0 ..< 8 {
			v |= u64(buf[base + bi]) << uint(bi * 8)
		}
		limbs[i] = v
	}
	return nat_val_from_limbs_trim(limbs), true
}

nat_val_from_u128 :: proc(x: u128) -> Nat_Val {
	if x <= u128(max(u64)) { return Nat_Val{small = u64(x)} }
	out := make([]u64, 2, context.temp_allocator)
	out[0] = u64(x)
	out[1] = u64(x >> 64)
	return Nat_Val{is_big = true, limbs = out}
}

eval_nat_binop_vals :: proc(ids: ^Builtin_Ids, cid: NameId, na, nb: Nat_Val) -> (Nat_Val, bool) {
	switch cid {
	case ids.nat_land:
		return nat_val_bitop(na, nb, 0), true
	case ids.nat_lor:
		return nat_val_bitop(na, nb, 1), true
	case ids.nat_xor:
		return nat_val_bitop(na, nb, 2), true
	case ids.nat_shiftRight:
		return nat_val_shr(na, nb), true
	}

	if !na.is_big && !nb.is_big {
		switch cid {
		case ids.nat_add:
			return nat_val_from_u128(u128(na.small) + u128(nb.small)), true
		case ids.nat_mul:
			return nat_val_from_u128(u128(na.small) * u128(nb.small)), true
		case ids.nat_sub:
			return Nat_Val{small = na.small >= nb.small ? na.small - nb.small : 0}, true
		case ids.nat_div:
			return Nat_Val{small = nb.small == 0 ? 0 : na.small / nb.small}, true
		case ids.nat_mod:
			return Nat_Val{small = nb.small == 0 ? na.small : na.small % nb.small}, true
		case ids.nat_shiftLeft:
			if na.small == 0 { return Nat_Val{}, true }
			if nb.small < 64 && (na.small << uint(nb.small)) >> uint(nb.small) == na.small {
				return Nat_Val{small = na.small << uint(nb.small)}, true
			}
		}
	}

	switch cid {
	case ids.nat_sub:
		if nat_val_cmp(na, nb) <= 0 { return Nat_Val{}, true }
	case ids.nat_div:
		if nat_val_is_zero(nb) { return Nat_Val{}, true }
	case ids.nat_mod:
		if nat_val_is_zero(nb) { return na, true }
		if nat_val_cmp(na, nb) < 0 { return na, true }
	case ids.nat_shiftLeft:
		if nat_val_is_zero(na) { return Nat_Val{}, true }
		if nat_val_is_zero(nb) { return na, true }
		if nb.is_big { return {}, false }
		if u64(nat_val_bitlen(na)) + nb.small > u64(MAX_BIGNAT_BITS) { return {}, false }
	case ids.nat_pow:
		if nat_val_is_zero(nb) { return Nat_Val{small = 1}, true }
		if !na.is_big && na.small <= 1 { return na, true }
		if nb.is_big { return {}, false }
		bl := nat_val_bitlen(na)
		if u64(bl - 1) * nb.small >= u64(MAX_BIGNAT_BITS) { return {}, false }
	}

	ba, bb, br: big.Int
	defer big.destroy(&ba, &bb, &br)
	if !nat_val_to_big(na, &ba) || !nat_val_to_big(nb, &bb) { return {}, false }

	berr: big.Error
	switch cid {
	case ids.nat_add:
		berr = big.int_add(&br, &ba, &bb)
	case ids.nat_mul:
		berr = big.int_mul(&br, &ba, &bb)
	case ids.nat_sub:
		berr = big.int_sub(&br, &ba, &bb)
	case ids.nat_div:
		berr = big.int_div(&br, &ba, &bb)
	case ids.nat_mod:
		berr = big.int_mod(&br, &ba, &bb)
	case ids.nat_pow:
		berr = big.int_pow(&br, &ba, int(nb.small))
	case ids.nat_shiftLeft:
		berr = big.int_shl(&br, &ba, int(nb.small))
	case:
		return {}, false
	}
	if berr != nil { return {}, false }
	return big_to_nat_val(&br)
}

eval_nat_binop_expr :: proc(k: ^Kernel, cid: NameId, args: []ExprId) -> (Nat_Val, bool) {
	if len(args) != 2 { return {}, false }
	na, oka := expr_to_nat_val(k, args[0])
	nb, okb := expr_to_nat_val(k, args[1])
	if !oka || !okb { return {}, false }
	return eval_nat_binop_vals(&k.env.ids, cid, na, nb)
}

expr_to_nat_val :: proc(k: ^Kernel, e: ExprId) -> (Nat_Val, bool) {
	if e == EXPR_NIL { return {}, false }
	ids := &k.env.ids
	{
		buf: [16]ExprId
		head, args := collect_spine(k, e, buf[:])
		hn := expr_get(k, head)
		if hn.kind == .Const && is_nat_binop_id(ids, NameId(hn.a)) {
			if v, ok := eval_nat_binop_expr(k, NameId(hn.a), args); ok { return v, true }
		}
	}
	nf, err := whnf(k, e)
	if err != "" { return {}, false }
	{
		buf: [16]ExprId
		head, args := collect_spine(k, nf, buf[:])
		hn := expr_get(k, head)
		if hn.kind == .Const && is_nat_binop_id(ids, NameId(hn.a)) {
			if v, ok := eval_nat_binop_expr(k, NameId(hn.a), args); ok { return v, true }
		}
	}
	return nat_of_nf_val(k, nf, 0)
}

nat_of_nf_val :: proc(k: ^Kernel, e: ExprId, depth: int) -> (Nat_Val, bool) {
	if e == EXPR_NIL || depth > 10000 { return {}, false }
	n := expr_get(k, e)
	if n.kind == .LitNat {
		return nat_val_from_expr_node(k, n), true
	}
	buf: [8]ExprId
	head, args := collect_spine(k, e, buf[:])
	hn := expr_get(k, head)
	if hn.kind == .Const {
		cid := NameId(hn.a)
		if cid == k.env.ids.nat_zero && len(args) == 0 {
			return Nat_Val{}, true
		}
		if cid == k.env.ids.nat_succ && len(args) == 1 {
			sub, ok := nat_of_nf_val(k, args[0], depth + 1)
			if ok {
				return nat_val_add_one(sub)
			}
		}
	}
	return {}, false
}

bool_const :: #force_inline proc(k: ^Kernel, b: bool) -> ExprId {
	return k_mk_const(k, b ? k.env.ids.bool_true : k.env.ids.bool_false)
}

// Constructor view: LitNat(0) -> Nat.zero, LitNat(n>0) -> Nat.succ [LitNat(n-1)], LitStr -> String.ofList [...].
whnf_ctor_view :: proc(k: ^Kernel, e: ExprId, ind_id: NameId, field_buf: []ExprId, allow_large_lit := false) -> (ctor_id: NameId, fields: []ExprId, ok: bool, err: string) {
	match_nf :: proc(k: ^Kernel, term: ExprId, ind_id: NameId, field_buf: []ExprId, allow_large_lit: bool) -> (NameId, []ExprId, bool) {
		tn := expr_get(k, term)
		if tn.kind == .LitNat && ind_id == k.env.ids.nat {
			nv := nat_val_from_expr_node(k, tn)
			if !allow_large_lit && (nv.is_big || nv.small > 64) {
				return NAME_ANON, nil, false
			}
			if nat_val_is_zero(nv) {
				return k.env.ids.nat_zero, nil, true
			}
			field_buf[0] = k_mk_nat_val(k, nat_val_sub_one(nv))
			return k.env.ids.nat_succ, field_buf[:1], true
		}
		if tn.kind == .LitStr && ind_id == k.env.ids.str {
			if sexpr, sok := k_litstr_to_expr(k, litstr_get(k, tn.a)); sok {
				sw, serr := whnf(k, sexpr)
				if serr == "" {
					return match_nf(k, sw, ind_id, field_buf, allow_large_lit)
				}
			}
			return NAME_ANON, nil, false
		}
		sbuf: [64]ExprId
		head, args := collect_spine(k, term, sbuf[:])
		hn := expr_get(k, head)
		if hn.kind == .Const {
			cd, cok := env_get_id(k.env, NameId(hn.a))
			if cok && cd.kind == .Ctor && cd.ind_id == ind_id {
				ind, iok := env_get_id(k.env, ind_id)
				nparams := iok ? int(ind.num_params) : 0
				if len(args) >= nparams {
					nfields := len(args) - nparams
					if nfields == 0 { return NameId(hn.a), nil, true }
					out := nfields <= len(field_buf) ? field_buf[:nfields] : make([]ExprId, nfields, context.temp_allocator)
					for i in 0 ..< nfields { out[i] = args[nparams + i] }
					return NameId(hn.a), out, true
				}
			}
		}
		return NAME_ANON, nil, false
	}

	if !k.in_struct_eta {
		if cached, hit := flat_u32_get(&k.whnf_cache, u32(e)); hit {
			ce := ExprId(cached)
			if cid, fs, matched := match_nf(k, ce, ind_id, field_buf, allow_large_lit); matched {
				return cid, fs, true, ""
			}
			if allow_large_lit || expr_get(k, ce).kind != .LitNat {
				return NAME_ANON, nil, false, ""
			}
		}
	}

	nf, werr := whnf_no_delta(k, e)
	if werr != "" { return NAME_ANON, nil, false, werr }

	if cid, fs, matched := match_nf(k, nf, ind_id, field_buf, allow_large_lit); matched {
		return cid, fs, true, ""
	}
	nf2, werr2 := whnf(k, e)
	if werr2 != "" { return NAME_ANON, nil, false, werr2 }
	if nf2 != nf {
		if cid, fs, matched := match_nf(k, nf2, ind_id, field_buf, allow_large_lit); matched {
			return cid, fs, true, ""
		}
	}
	return NAME_ANON, nil, false, ""
}

is_ctor_of :: proc(k: ^Kernel, e: ExprId, ind_id: NameId) -> bool {
	fbuf: [16]ExprId
	_, _, ok, _ := whnf_ctor_view(k, e, ind_id, fbuf[:])
	return ok
}

special_const_reduce :: proc(k: ^Kernel, head_expr_id: ExprId, head_id: NameId, head_lvls: []LevelId, args: []ExprId) -> (result: ExprId, consumed: int, handled: bool, err: string) {
	ids := &k.env.ids
	if head_id == ids.nat_succ && len(args) == 1 {
		if n, okk := expr_to_nat_val(k, args[0]); okk {
			if n1, ok1 := nat_val_add_one(n); ok1 {
				return k_mk_nat_val(k, n1), 1, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_add || head_id == ids.nat_mul || head_id == ids.nat_sub {
		if len(args) == 2 {
			na, oka := expr_to_nat_val(k, args[0])
			nb, okb := expr_to_nat_val(k, args[1])
			if !oka || !okb {
				fbuf: [4]ExprId
				cb, fb, okb2, _ := whnf_ctor_view(k, args[1], ids.nat, fbuf[:])
				if okb2 && head_id == ids.nat_add {
					if cb == ids.nat_zero { return args[0], 2, true, "" }
					if len(fb) >= 1 {
						return k_mk_app(k, k_mk_const(k, ids.nat_succ), k_app_spine(k, k_mk_const(k, ids.nat_add), []ExprId{args[0], fb[0]})), 2, true, ""
					}
				}
				if okb2 && head_id == ids.nat_mul {
					if cb == ids.nat_zero { return k_mk_litnat(k, 0), 2, true, "" }
					if len(fb) >= 1 {
						return k_app_spine(k, k_mk_const(k, ids.nat_add), []ExprId{k_app_spine(k, k_mk_const(k, ids.nat_mul), []ExprId{args[0], fb[0]}), args[0]}), 2, true, ""
					}
				}
				if okb2 && head_id == ids.nat_sub {
					if cb == ids.nat_zero { return args[0], 2, true, "" }
					if len(fb) >= 1 {
						return k_mk_app(k, k_mk_const(k, ids.nat_pred), k_app_spine(k, k_mk_const(k, ids.nat_sub), []ExprId{args[0], fb[0]})), 2, true, ""
					}
				}
			}
			if oka && okb {
				if v, okv := eval_nat_binop_vals(ids, head_id, na, nb); okv {
					return k_mk_nat_val(k, v), 2, true, ""
				}
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_beq && len(args) == 2 {
		na, oka := expr_to_nat_val(k, args[0])
		nb, okb := expr_to_nat_val(k, args[1])
		if oka && okb { return bool_const(k, nat_val_eq(na, nb)), 2, true, "" }
		fbuf1: [4]ExprId
		fbuf2: [4]ExprId
		ca, fa, oka2, _ := whnf_ctor_view(k, args[0], ids.nat, fbuf1[:])
		cb, fb, okb2, _ := whnf_ctor_view(k, args[1], ids.nat, fbuf2[:])
		if oka2 && okb2 {
			if ca == ids.nat_zero && cb == ids.nat_zero { return bool_const(k, true), 2, true, "" }
			if ca == ids.nat_zero || cb == ids.nat_zero { return bool_const(k, false), 2, true, "" }
			if len(fa) >= 1 && len(fb) >= 1 {
				return k_app_spine(k, k_mk_const(k, ids.nat_beq), []ExprId{fa[0], fb[0]}), 2, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_ble && len(args) == 2 {
		na, oka := expr_to_nat_val(k, args[0])
		nb, okb := expr_to_nat_val(k, args[1])
		if oka && okb { return bool_const(k, nat_val_cmp(na, nb) <= 0), 2, true, "" }
		fbuf1: [4]ExprId
		fbuf2: [4]ExprId
		ca, fa, oka2, _ := whnf_ctor_view(k, args[0], ids.nat, fbuf1[:])
		cb, fb, okb2, _ := whnf_ctor_view(k, args[1], ids.nat, fbuf2[:])
		if oka2 && okb2 {
			if ca == ids.nat_zero { return bool_const(k, true), 2, true, "" }
			if cb == ids.nat_zero { return bool_const(k, false), 2, true, "" }
			if len(fa) >= 1 && len(fb) >= 1 {
				return k_app_spine(k, k_mk_const(k, ids.nat_ble), []ExprId{fa[0], fb[0]}), 2, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_div && len(args) == 2 {
		if v, okv := eval_nat_binop_expr(k, head_id, args); okv {
			return k_mk_nat_val(k, v), 2, true, ""
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_mod && len(args) == 2 {
		if v, okv := eval_nat_binop_expr(k, head_id, args); okv {
			return k_mk_nat_val(k, v), 2, true, ""
		}
		fbuf: [4]ExprId
		ca, fa, oka2, _ := whnf_ctor_view(k, args[0], ids.nat, fbuf[:])
		if oka2 && ca == ids.nat_zero { return k_mk_litnat(k, 0), 2, true, "" }
		if oka2 && ca == ids.nat_succ && len(fa) >= 1 {
			succ_a := k_mk_app(k, k_mk_const(k, ids.nat_succ), fa[0])
			le_app := k_app_spine(k, k_mk_const(k, ids.le_le, []LevelId{LEVEL_ZERO}), []ExprId{k_mk_const(k, ids.nat), k_mk_const(k, ids.instLENat), args[1], succ_a})
			dec_app := k_app_spine(k, k_mk_const(k, ids.nat_decLe), []ExprId{args[1], succ_a})
			core_app := k_app_spine(k, k_mk_const(k, ids.nat_modCore), []ExprId{succ_a, args[1]})
			return k_app_spine(k, k_mk_const(k, ids.ite, []LevelId{LEVEL_ONE}), []ExprId{k_mk_const(k, ids.nat), le_app, dec_app, core_app, succ_a}), 2, true, ""
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_pow && len(args) == 2 {
		na, oka := expr_to_nat_val(k, args[0])
		nb, okb := expr_to_nat_val(k, args[1])
		if !oka || !okb {
			fbuf: [4]ExprId
			cb, fb, okb2, _ := whnf_ctor_view(k, args[1], ids.nat, fbuf[:])
			if okb2 {
				if cb == ids.nat_zero { return k_mk_litnat(k, 1), 2, true, "" }
				if len(fb) >= 1 {
					return k_app_spine(k, k_mk_const(k, ids.nat_mul), []ExprId{k_app_spine(k, k_mk_const(k, ids.nat_pow), []ExprId{args[0], fb[0]}), args[0]}), 2, true, ""
				}
			}
		}
		if oka && okb {
			if v, okv := eval_nat_binop_vals(ids, head_id, na, nb); okv {
				return k_mk_nat_val(k, v), 2, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if (head_id == ids.nat_land || head_id == ids.nat_lor || head_id == ids.nat_xor) && len(args) == 2 {
		if v, okv := eval_nat_binop_expr(k, head_id, args); okv {
			return k_mk_nat_val(k, v), 2, true, ""
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_shiftLeft && len(args) == 2 {
		na, oka := expr_to_nat_val(k, args[0])
		nb, okb := expr_to_nat_val(k, args[1])
		if !oka || !okb {
			fbuf: [4]ExprId
			cb, fb, okb2, _ := whnf_ctor_view(k, args[1], ids.nat, fbuf[:])
			if okb2 && cb == ids.nat_zero { return args[0], 2, true, "" }
			if okb2 && cb == ids.nat_succ && len(fb) >= 1 {
				return k_app_spine(k, k_mk_const(k, ids.nat_shiftLeft), []ExprId{k_app_spine(k, k_mk_const(k, ids.nat_mul), []ExprId{k_mk_litnat(k, 2), args[0]}), fb[0]}), 2, true, ""
			}
		}
		if oka && okb {
			if v, okv := eval_nat_binop_vals(ids, head_id, na, nb); okv {
				return k_mk_nat_val(k, v), 2, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_shiftRight && len(args) == 2 {
		na, oka := expr_to_nat_val(k, args[0])
		nb, okb := expr_to_nat_val(k, args[1])
		if !oka || !okb {
			fbuf: [4]ExprId
			cb, fb, okb2, _ := whnf_ctor_view(k, args[1], ids.nat, fbuf[:])
			if okb2 && cb == ids.nat_zero { return args[0], 2, true, "" }
			if okb2 && cb == ids.nat_succ && len(fb) >= 1 {
				return k_app_spine(k, k_mk_const(k, ids.nat_div), []ExprId{k_app_spine(k, k_mk_const(k, ids.nat_shiftRight), []ExprId{args[0], fb[0]}), k_mk_litnat(k, 2)}), 2, true, ""
			}
		}
		if oka && okb {
			if v, okv := eval_nat_binop_vals(ids, head_id, na, nb); okv {
				return k_mk_nat_val(k, v), 2, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.nat_decEq && len(args) == 2 {
		na, oka := expr_to_nat_val(k, args[0])
		nb, okb := expr_to_nat_val(k, args[1])
		if oka && okb && nat_val_eq(na, nb) {
			lt := k_mk_nat_val(k, na)
			eq_ty := k_app_spine(k, k_mk_const(k, ids.eq, []LevelId{LEVEL_ONE}), []ExprId{k_mk_const(k, ids.nat), lt, lt})
			proof := k_app_spine(k, k_mk_const(k, ids.eq_refl, []LevelId{LEVEL_ONE}), []ExprId{k_mk_const(k, ids.nat), lt})
			return k_app_spine(k, k_mk_const(k, ids.decidable_isTrue), []ExprId{eq_ty, proof}), 2, true, ""
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.bool_reflects && len(args) == 2 {
		bw, werr := whnf_no_delta(k, args[0])
		if werr != "" { return EXPR_NIL, 0, false, werr }
		sbuf: [8]ExprId
		bhead, _ := collect_spine(k, bw, sbuf[:])
		bn := expr_get(k, bhead)
		if bn.kind == .Const {
			if NameId(bn.a) == ids.bool_true { return args[1], 2, true, "" }
			if NameId(bn.a) == ids.bool_false { return k_mk_app(k, k_mk_const(k, ids.not_), args[1]), 2, true, "" }
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.quot_lift && len(args) >= 6 {
		q := args[5]
		f := args[3]
		fbuf: [4]ExprId
		cn, _, okk, werr := whnf_ctor_view(k, q, ids.quot, fbuf[:])
		if werr != "" { return EXPR_NIL, 0, false, werr }
		if okk && cn == ids.quot_mk {
			qnf, _ := whnf_no_delta(k, q)
			qbuf: [8]ExprId
			_, qargs := collect_spine(k, qnf, qbuf[:])
			if len(qargs) >= 1 {
				return k_mk_app(k, f, qargs[len(qargs) - 1]), 6, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}
	if head_id == ids.quot_ind && len(args) >= 5 {
		q := args[4]
		h := args[3]
		fbuf: [4]ExprId
		cn, _, okk, werr := whnf_ctor_view(k, q, ids.quot, fbuf[:])
		if werr != "" { return EXPR_NIL, 0, false, werr }
		if okk && cn == ids.quot_mk {
			qnf, _ := whnf_no_delta(k, q)
			qbuf: [8]ExprId
			_, qargs := collect_spine(k, qnf, qbuf[:])
			if len(qargs) >= 1 {
				return k_mk_app(k, h, qargs[len(qargs) - 1]), 5, true, ""
			}
		}
		return EXPR_NIL, 0, false, ""
	}

	// Recursor iota
	decl, dok := env_get_id(k.env, head_id)
	if dok && decl.kind == .Recursor {
		needed := int(decl.num_params + decl.num_motives + decl.num_minors + decl.num_indices + 1)
		if needed <= 0 || len(args) < needed { return EXPR_NIL, 0, false, "" }
		major := args[needed - 1]
		fbuf: [32]ExprId
		ctor_id, fields, is_ctor, werr := whnf_ctor_view(k, major, decl.rec_ind_id, fbuf[:], true)
		if werr != "" { return EXPR_NIL, 0, false, werr }
		if !is_ctor && decl.k_flag && len(decl.rules) == 1 {
			rc := decl.rules[0]
			cd, cok := env_get_id(k.env, rc.ctor_id)
			if cok && cd.num_fields == 0 {
				maj_ty, e1 := infer_type_only(k, major)
				cand_ty := EXPR_NIL
				e2 := "no type"
				if e1 == "" {
					mw, werrk := whnf(k, maj_ty)
					if werrk == "" {
						mbuf: [16]ExprId
						mhead, _ := collect_spine(k, mw, mbuf[:])
						mhn := expr_get(k, mhead)
						if mhn.kind == .Const {
							cand_args := args[:int(decl.num_params)]
							lbuf: [16]LevelId
							cand := k_app_spine(k, k_mk_const(k, rc.ctor_id, copy_const_lvls(k, mhn, lbuf[:])), cand_args)
							cand_ty, e2 = infer_type_only(k, cand)
						}
					}
				}
				if e1 == "" && e2 == "" {
					eqk, derr := is_def_eq(k, cand_ty, maj_ty)
					if derr != "" { return EXPR_NIL, 0, true, derr }
					if eqk {
						ctor_id = rc.ctor_id
						fields = nil
						is_ctor = true
					}
				}
			}
		}
		if !is_ctor && !decl.k_flag && len(decl.rules) == 1 && decl.num_indices == 0 {
			ind, iok := env_get_id(k.env, decl.rec_ind_id)
			if iok && ind.is_nonrec_single_ctor {
				maj_ty, merr := infer_type_only(k, major)
				if merr == "" && !is_prop_type(k, maj_ty) {
					mw, werrk := whnf(k, maj_ty)
					if werrk == "" {
						mbuf: [16]ExprId
						mhead, _ := collect_spine(k, mw, mbuf[:])
						mhn := expr_get(k, mhead)
						if mhn.kind == .Const && NameId(mhn.a) == decl.rec_ind_id {
							rc := decl.rules[0]
							cd, cok := env_get_id(k.env, rc.ctor_id)
							if cok {
								nf := int(cd.num_fields)
								eta_fields := nf == 0 ? nil : (nf <= len(fbuf) ? fbuf[:nf] : make([]ExprId, nf, context.temp_allocator))
								for i in 0 ..< nf {
									eta_fields[i] = k_mk_proj(k, decl.rec_ind_id, u32(i), major)
								}
								ctor_id = rc.ctor_id
								fields = eta_fields
								is_ctor = true
							}
						}
					}
				}
			}
		}
		if !is_ctor { return EXPR_NIL, 0, false, "" }
		rule_rhs := EXPR_NIL
		rule_found := false
		for r in decl.rules {
			if r.ctor_id == ctor_id { rule_rhs = r.rhs; rule_found = true; break }
		}
		spine := args[:needed]
		if rule_found && rule_rhs != EXPR_NIL {
			tmpl := rule_rhs
			if len(decl.level_params) > 0 {
				if len(decl.rules) == 1 {
					if cached, hit := flat_u32_get(&k.unfold_cache, u32(head_expr_id)); hit {
						tmpl = ExprId(cached)
					} else {
						tmpl = instantiate_level_params(k, rule_rhs, decl.level_params, head_lvls)
						flat_u32_put(&k.unfold_cache, u32(head_expr_id), u32(tmpl))
					}
				} else {
					tmpl = instantiate_level_params(k, rule_rhs, decl.level_params, head_lvls)
				}
			}
			res, rerr := instantiate_rec_rhs(k, tmpl, spine, fields)
			if rerr != "" { return EXPR_NIL, 0, true, rerr }
			return res, needed, true, ""
		}
		// Generic fallback (when rules have nil rhs)
		cd, cok := env_get_id(k.env, ctor_id)
		if !cok { return EXPR_NIL, 0, false, "" }
		minor_pos := int(decl.num_params + decl.num_motives + cd.ctor_idx)
		if minor_pos >= needed - 1 { return EXPR_NIL, 0, false, "" }
		minor := args[minor_pos]
		res_args: [dynamic]ExprId
		res_args.allocator = context.temp_allocator
		head_expr := k_mk_const(k, head_id, head_lvls)
		for f in fields {
			append(&res_args, f)
			if is_ctor_of(k, f, decl.rec_ind_id) || expr_get(k, f).kind == .LitNat {
				rcall := k_app_spine(k, head_expr, args[:needed - 1])
				rcall = k_mk_app(k, rcall, f)
				append(&res_args, rcall)
			}
		}
		res := k_app_spine(k, minor, res_args[:])
		return res, needed, true, ""
	}
	return EXPR_NIL, 0, false, ""
}

delta_unfold_const :: proc(k: ^Kernel, head: ExprId, hn: Expr_Node) -> (ExprId, bool, string) {
	cid := NameId(hn.a)
	decl, ok := env_get_id(k.env, cid)
	if !ok || decl.kind != .Def || decl.value == EXPR_NIL { return head, false, "" }
	if len(decl.level_params) == 0 {
		if hn.c != 0 {
			return EXPR_NIL, false, fmt.tprintf("constant %s: level arity mismatch in delta unfold", env_name_str(k.env, cid))
		}
		return decl.value, true, ""
	}
	if int(hn.c) != len(decl.level_params) {
		return EXPR_NIL, false, fmt.tprintf("constant %s: level arity mismatch in delta unfold", env_name_str(k.env, cid))
	}
	if cached, hit := flat_u32_get(&k.unfold_cache, u32(head)); hit {
		return ExprId(cached), true, ""
	}
	lbuf: [16]LevelId
	hlvls := copy_const_lvls(k, hn, lbuf[:])
	unfolded := instantiate_level_params(k, decl.value, decl.level_params, hlvls)
	flat_u32_put(&k.unfold_cache, u32(head), u32(unfolded))
	return unfolded, true, ""
}

delta_unfold :: proc(k: ^Kernel, e: ExprId) -> (ExprId, bool, string) {
	sbuf: [64]ExprId
	head, args := collect_spine(k, e, sbuf[:])
	hn := expr_get(k, head)
	if hn.kind != .Const { return e, false, "" }
	unfolded, did, err := delta_unfold_const(k, head, hn)
	if err != "" || !did { return unfolded, did, err }
	if len(args) > 0 && expr_get(k, unfolded).kind == .Lam {
		n_lams := 0
		lam_body := unfolded
		for n_lams < len(args) && n_lams < 32 {
			ln := expr_get(k, lam_body)
			if ln.kind != .Lam { break }
			lam_body = ExprId(ln.c)
			n_lams += 1
		}
		unfolded = instantiate_rev(k, lam_body, args[:n_lams])
		args = args[n_lams:]
	}
	if len(args) > 0 { unfolded = k_app_spine(k, unfolded, args) }
	return unfolded, true, ""
}

whnf_no_delta :: proc(k: ^Kernel, e_in: ExprId) -> (ExprId, string) {
	if e_in == EXPR_NIL { return EXPR_NIL, "whnf of nil expression" }
	if k.depth > KERNEL_DEPTH_LIMIT { return EXPR_NIL, "whnf_no_delta recursion depth exceeded" }
	k.depth += 1
	defer k.depth -= 1
	return whnf_core(k, e_in, false)
}

whnf :: proc(k: ^Kernel, e: ExprId) -> (ExprId, string) {
	if e == EXPR_NIL { return EXPR_NIL, "whnf of nil expression" }
	cacheable := !k.in_struct_eta
	if cacheable {
		if r, hit := flat_u32_get(&k.whnf_cache, u32(e)); hit { return ExprId(r), "" }
	}
	if k.depth > KERNEL_DEPTH_LIMIT { return EXPR_NIL, "whnf recursion depth exceeded" }
	k.depth += 1
	r, err := whnf_core(k, e, true)
	k.depth -= 1
	if err == "" && cacheable {
		flat_u32_put(&k.whnf_cache, u32(e), u32(r))
	}
	return r, err
}

whnf_core :: proc(k: ^Kernel, e_in: ExprId, allow_delta: bool) -> (ExprId, string) {
	proj_extract :: proc(k: ^Kernel, sc: ExprId, struct_id: NameId, pidx: u32, sbuf: []ExprId) -> (ExprId, bool) {
		shead, sargs := collect_spine(k, sc, sbuf)
		shn := expr_get(k, shead)
		if shn.kind == .Const {
			cd, cok := env_get_id(k.env, NameId(shn.a))
			if cok && cd.kind == .Ctor && cd.ind_id == struct_id {
				ind, iok := env_get_id(k.env, struct_id)
				nparams := iok ? ind.num_params : 0
				if u32(len(sargs)) >= nparams + cd.num_fields {
					fi := nparams + pidx
					if fi >= nparams && fi < u32(len(sargs)) {
						return sargs[fi], true
					}
				}
			}
		}
		return EXPR_NIL, false
	}

	cur := e_in
	stk_fixed: [64]ExprId
	stk_dyn: [dynamic]ExprId
	stk_dyn.allocator = context.temp_allocator
	sp := 0
	did_reduce := false
	sbuf: [64]ExprId
	lbuf: [32]ExprId
	max_iters := allow_delta ? 200000 : 100000

	for _ in 0 ..< max_iters {
		if allow_delta && sp == 0 && !k.in_struct_eta && cur != e_in {
			if cached, hit := flat_u32_get(&k.whnf_cache, u32(cur)); hit {
				return ExprId(cached), ""
			}
		}
		if serr := kernel_step(k); serr != "" { return EXPR_NIL, serr }
		cn := expr_get(k, cur)
		for cn.kind == .App {
			arg := ExprId(cn.b)
			if sp < len(stk_fixed) && len(stk_dyn) == 0 {
				stk_fixed[sp] = arg
			} else {
				if len(stk_dyn) == 0 {
					reserve(&stk_dyn, 128)
					for i in 0 ..< sp { append(&stk_dyn, stk_fixed[i]) }
				}
				append(&stk_dyn, arg)
			}
			sp += 1
			cur = ExprId(cn.a)
			cn = expr_get(k, cur)
		}

		stk := len(stk_dyn) > 0 ? stk_dyn[:sp] : stk_fixed[:sp]
		switch cn.kind {
		case .Lam:
			if sp > 0 {
				n_lams := 0
				lam_body := cur
				for n_lams < sp && n_lams < len(lbuf) {
					ln := expr_get(k, lam_body)
					if ln.kind != .Lam { break }
					lbuf[n_lams] = stk[sp - 1 - n_lams]
					lam_body = ExprId(ln.c)
					n_lams += 1
				}
				sp -= n_lams
				if len(stk_dyn) > 0 { resize(&stk_dyn, sp) }
				cur = instantiate_rev(k, lam_body, lbuf[:n_lams])
				did_reduce = true
				continue
			}
		case .LetE:
			cur = instantiate(k, ExprId(cn.d), ExprId(cn.c))
			did_reduce = true
			continue
		case .FVar:
			if _, lval, ok := local_lookup(&k.local, cn.a); ok && lval != EXPR_NIL {
				cur = lval
				did_reduce = true
				continue
			}
		case .Proj:
			resolved := false
			if !k.in_struct_eta {
				if cached, hit := flat_u32_get(&k.whnf_cache, cn.c); hit {
					ce := ExprId(cached)
					if val, ok := proj_extract(k, ce, NameId(cn.a), cn.b, sbuf[:]); ok {
						cur = val
						did_reduce = true
						continue
					}
					if expr_get(k, ce).kind != .LitStr {
						resolved = true
					}
				}
			}
			if !resolved {
				sc_nf, serr := whnf_no_delta(k, ExprId(cn.c))
				if serr != "" { return EXPR_NIL, serr }
				if val, ok := proj_extract(k, sc_nf, NameId(cn.a), cn.b, sbuf[:]); ok {
					cur = val
					did_reduce = true
					continue
				}
				scn := expr_get(k, sc_nf)
				if scn.kind == .LitStr && NameId(cn.a) == k.env.ids.str {
					if sexpr, sok := k_litstr_to_expr(k, litstr_get(k, scn.a)); sok {
						sw, swerr := whnf(k, sexpr)
						if swerr == "" {
							if val, ok := proj_extract(k, sw, NameId(cn.a), cn.b, sbuf[:]); ok {
								cur = val
								did_reduce = true
								continue
							}
						}
					}
				}
				sc2, werr2 := whnf(k, ExprId(cn.c))
				if werr2 != "" { return EXPR_NIL, werr2 }
				if sc2 != sc_nf {
					if val, ok := proj_extract(k, sc2, NameId(cn.a), cn.b, sbuf[:]); ok {
						cur = val
						did_reduce = true
						continue
					}
				}
			}
		case .Const:
			if sp > 0 {
				args := sp <= len(sbuf) ? sbuf[:sp] : make([]ExprId, sp, context.temp_allocator)
				for i in 0 ..< sp { args[i] = stk[sp - 1 - i] }
				lbuf2: [16]LevelId
				res, consumed, handled, rerr := special_const_reduce(k, cur, NameId(cn.a), copy_const_lvls(k, cn, lbuf2[:]), args)
				if rerr != "" { return EXPR_NIL, rerr }
				if handled {
					sp -= consumed
					if len(stk_dyn) > 0 { resize(&stk_dyn, sp) }
					cur = res
					did_reduce = true
					continue
				}
			}
			if allow_delta {
				unfolded, did, derr := delta_unfold_const(k, cur, cn)
				if derr != "" { return EXPR_NIL, derr }
				if did {
					cur = unfolded
					did_reduce = true
					continue
				}
			}
		case .BVar, .Sort, .ForallE, .LitNat, .LitStr, .App:
		}

		if !did_reduce { return e_in, "" }
		for i := sp - 1; i >= 0; i -= 1 {
			cur = k_mk_app(k, cur, stk[i])
		}
		return cur, ""
	}
	return EXPR_NIL, allow_delta ? "whnf iteration limit exceeded" : "whnf_no_delta iteration limit exceeded"
}

// ---------- Type inference ----------

ensure_sort :: proc(k: ^Kernel, ty: ExprId) -> (LevelId, string) {
	w, err := whnf(k, ty)
	if err != "" { return LEVEL_ZERO, err }
	wn := expr_get(k, w)
	if wn.kind != .Sort {
		return LEVEL_ZERO, fmt.tprintf("expected Sort, got %s", expr_repr(k, w))
	}
	return LevelId(wn.a), ""
}

infer_type :: proc(k: ^Kernel, e: ExprId) -> (ExprId, string) {
	return infer_type_core(k, e, false)
}

infer_type_only :: proc(k: ^Kernel, e: ExprId) -> (ExprId, string) {
	return infer_type_core(k, e, true)
}

infer_type_core :: proc(k: ^Kernel, e: ExprId, infer_only: bool) -> (ExprId, string) {
	if e == EXPR_NIL { return infer_type_impl(k, e, infer_only) }
	cacheable := !k.in_struct_eta
	if cacheable {
		if infer_only {
			if ty, hit := flat_u32_get(&k.infer_only_cache, u32(e)); hit { return ExprId(ty), "" }
		} else {
			if ty, hit := flat_u32_get(&k.infer_cache, u32(e)); hit { return ExprId(ty), "" }
		}
	}
	if k.depth > KERNEL_DEPTH_LIMIT { return EXPR_NIL, "infer recursion depth exceeded" }
	k.depth += 1
	ty, err := infer_type_impl(k, e, infer_only)
	k.depth -= 1
	if err == "" && cacheable {
		if !infer_only {
			flat_u32_put(&k.infer_cache, u32(e), u32(ty))
		}
		flat_u32_put(&k.infer_only_cache, u32(e), u32(ty))
	}
	return ty, err
}

eta_expand_rec :: proc(k: ^Kernel, e: ExprId) -> (ExprId, bool) {
	sbuf: [64]ExprId
	head, args := collect_spine(k, e, sbuf[:])
	hn := expr_get(k, head)
	if hn.kind != .Const { return EXPR_NIL, false }
	decl, dok := env_get_id(k.env, NameId(hn.a))
	if !dok || decl.kind != .Recursor { return EXPR_NIL, false }
	needed := int(decl.num_params + decl.num_motives + decl.num_minors + decl.num_indices + 1)
	if needed <= 0 || len(args) < needed { return EXPR_NIL, false }
	ind, iok := env_get_id(k.env, decl.rec_ind_id)
	if !iok || ind.kind != .Inductive || len(ind.ctor_ids) != 1 { return EXPR_NIL, false }
	ctor, cok := env_get_id(k.env, ind.ctor_ids[0])
	if !cok || ctor.kind != .Ctor { return EXPR_NIL, false }
	minor_pos := int(decl.num_params + decl.num_motives)
	major := args[needed - 1]
	res := args[minor_pos]
	for j in 0 ..< ctor.num_fields {
		res = k_mk_app(k, res, k_mk_proj(k, decl.rec_ind_id, j, major))
	}
	for i in needed ..< len(args) {
		res = k_mk_app(k, res, args[i])
	}
	return res, true
}

infer_type_impl :: proc(k: ^Kernel, e: ExprId, infer_only: bool) -> (ExprId, string) {
	if e == EXPR_NIL { return EXPR_NIL, "infer_type of nil expression" }
	if serr := kernel_step(k); serr != "" { return EXPR_NIL, serr }
	n := expr_get(k, e)
	switch n.kind {
	case .BVar:
		return EXPR_NIL, fmt.tprintf("unbound de Bruijn variable #%d", n.a)
	case .FVar:
		if ty, _, ok := local_lookup(&k.local, n.a); ok {
			return ty, ""
		}
		return EXPR_NIL, fmt.tprintf("unbound free variable f%d", n.a)
	case .Sort:
		return k_mk_sort(k, k_level_succ(k, LevelId(n.a))), ""
	case .Const:
		cid := NameId(n.a)
		decl, ok := env_get_id(k.env, cid)
		if !ok {
			return EXPR_NIL, fmt.tprintf("unknown constant %s", env_name_str(k.env, cid))
		}
		if decl.type == EXPR_NIL {
			return EXPR_NIL, fmt.tprintf("constant %s has no type", env_name_str(k.env, cid))
		}
		lbuf: [16]LevelId
		lvls := copy_const_lvls(k, n, lbuf[:])
		if len(lvls) != len(decl.level_params) {
			return EXPR_NIL, fmt.tprintf("constant %s: expected %d level argument(s), got %d", env_name_str(k.env, cid), len(decl.level_params), len(lvls))
		}
		return instantiate_level_params(k, decl.type, decl.level_params, lvls), ""
	case .App:
		fn_ty, err := infer_type_core(k, ExprId(n.a), infer_only)
		if err != "" { return EXPR_NIL, err }
		w, werr := whnf(k, fn_ty)
		if werr != "" { return EXPR_NIL, werr }
		wn := expr_get(k, w)
		for wn.kind != .ForallE {
			ew, eok := eta_expand_rec(k, w)
			if !eok { break }
			nw, werr2 := whnf(k, ew)
			if werr2 != "" { return EXPR_NIL, werr2 }
			w = nw
			wn = expr_get(k, w)
		}
		if wn.kind != .ForallE {
			return EXPR_NIL, fmt.tprintf("application of non-function: head type %s is not a Pi type", expr_repr(k, w))
		}
		if !infer_only {
			arg_ty, aerr := infer_type_core(k, ExprId(n.b), false)
			if aerr != "" { return EXPR_NIL, aerr }
			eq, derr := is_def_eq(k, arg_ty, ExprId(wn.b))
			if derr != "" { return EXPR_NIL, derr }
			if !eq {
				return EXPR_NIL, fmt.tprintf("argument type mismatch: got %s, expected %s", expr_repr(k, arg_ty), expr_repr(k, ExprId(wn.b)))
			}
		}
		return instantiate(k, ExprId(wn.c), ExprId(n.b)), ""
	case .Lam:
		if !infer_only {
			dom_ty, err := infer_type_core(k, ExprId(n.b), false)
			if err != "" { return EXPR_NIL, err }
			if _, serr := ensure_sort(k, dom_ty); serr != "" {
				return EXPR_NIL, fmt.tprintf("lambda domain is not a sort: %s", serr)
			}
		}
		saved := len(k.local.stack)
		fid := local_push(&k.local, ExprId(n.b), EXPR_NIL)
		body_ty, berr := infer_type_core(k, instantiate(k, ExprId(n.c), k_mk_fvar(k, fid)), infer_only)
		local_pop_to(&k.local, saved)
		if berr != "" { return EXPR_NIL, berr }
		return k_mk_forall(k, NameId(n.a), ExprId(n.b), abstract_fvar(k, body_ty, fid), n.binder_info), ""
	case .ForallE:
		dom_ty, err := infer_type_core(k, ExprId(n.b), infer_only)
		if err != "" { return EXPR_NIL, err }
		u, serr := ensure_sort(k, dom_ty)
		if serr != "" { return EXPR_NIL, serr }
		saved := len(k.local.stack)
		fid := local_push(&k.local, ExprId(n.b), EXPR_NIL)
		body_ty, berr := infer_type_core(k, instantiate(k, ExprId(n.c), k_mk_fvar(k, fid)), infer_only)
		local_pop_to(&k.local, saved)
		if berr != "" { return EXPR_NIL, berr }
		v, serr2 := ensure_sort(k, body_ty)
		if serr2 != "" { return EXPR_NIL, serr2 }
		return k_mk_sort(k, k_level_imax(k, u, v)), ""
	case .LetE:
		if !infer_only {
			ty_ty, err := infer_type_core(k, ExprId(n.b), false)
			if err != "" { return EXPR_NIL, err }
			if _, serr := ensure_sort(k, ty_ty); serr != "" { return EXPR_NIL, serr }
			val_ty, verr := infer_type_core(k, ExprId(n.c), false)
			if verr != "" { return EXPR_NIL, verr }
			eq, derr := is_def_eq(k, val_ty, ExprId(n.b))
			if derr != "" { return EXPR_NIL, derr }
			if !eq {
				return EXPR_NIL, fmt.tprintf("let value type mismatch: got %s, expected %s", expr_repr(k, val_ty), expr_repr(k, ExprId(n.b)))
			}
		}
		saved := len(k.local.stack)
		fid := local_push(&k.local, ExprId(n.b), ExprId(n.c))
		res, rerr := infer_type_core(k, instantiate(k, ExprId(n.d), k_mk_fvar(k, fid)), infer_only)
		local_pop_to(&k.local, saved)
		if rerr != "" { return EXPR_NIL, rerr }
		return k_mk_let(k, NameId(n.a), ExprId(n.b), ExprId(n.c), abstract_fvar(k, res, fid)), ""
	case .Proj:
		return infer_proj(k, n, infer_only)
	case .LitNat:
		return k_mk_const(k, k.env.ids.nat), ""
	case .LitStr:
		return k_mk_const(k, k.env.ids.str), ""
	}
	return EXPR_NIL, "infer_type: unknown expression kind"
}

infer_proj :: proc(k: ^Kernel, n: Expr_Node, infer_only: bool) -> (ExprId, string) {
	struct_id := NameId(n.a)
	pidx := n.b
	scrut := ExprId(n.c)
	struct_name := env_name_str(k.env, struct_id)
	s_ty, err := infer_type_core(k, scrut, infer_only)
	if err != "" { return EXPR_NIL, err }
	w, werr := whnf(k, s_ty)
	if werr != "" { return EXPR_NIL, werr }
	sbuf: [32]ExprId
	head, sargs := collect_spine(k, w, sbuf[:])
	hn := expr_get(k, head)
	if hn.kind != .Const {
		return EXPR_NIL, fmt.tprintf("projection %s.%d: scrutinee type %s is not an inductive", struct_name, pidx, expr_repr(k, w))
	}
	hid := NameId(hn.a)
	if hid != struct_id {
		return EXPR_NIL, fmt.tprintf("projection: expected structure %s, got %s", struct_name, env_name_str(k.env, hid))
	}
	ind, iok := env_get_id(k.env, hid)
	if !iok || ind.kind != .Inductive {
		return EXPR_NIL, fmt.tprintf("projection: %s is not an inductive", struct_name)
	}
	if len(ind.ctor_ids) != 1 {
		return EXPR_NIL, fmt.tprintf("projection %s.%d: %s does not have exactly one constructor", struct_name, pidx, struct_name)
	}
	ctor, cok := env_get_id(k.env, ind.ctor_ids[0])
	if !cok || ctor.kind != .Ctor {
		return EXPR_NIL, fmt.tprintf("projection: constructor %s not found", env_name_str(k.env, ind.ctor_ids[0]))
	}
	if pidx >= ctor.num_fields {
		return EXPR_NIL, fmt.tprintf("projection index %d out of range for %s (%d field(s))", pidx, struct_name, ctor.num_fields)
	}
	lbuf: [16]LevelId
	hlvls := copy_const_lvls(k, hn, lbuf[:])
	if len(hlvls) != len(ctor.level_params) {
		return EXPR_NIL, fmt.tprintf("projection: level arity mismatch for %s", struct_name)
	}
	if u32(len(sargs)) < ind.num_params {
		return EXPR_NIL, fmt.tprintf("projection: %s applied to too few parameters", struct_name)
	}
	cur := instantiate_level_params(k, ctor.type, ctor.level_params, hlvls)
	for i in 0 ..< ind.num_params {
		cn := expr_get(k, cur)
		if cn.kind != .ForallE {
			return EXPR_NIL, fmt.tprintf("projection: constructor %s type malformed (params)", env_name_str(k.env, ctor.name_id))
		}
		cur = instantiate(k, ExprId(cn.c), sargs[i])
	}
	scrut_is_prop := is_prop_type(k, w)
	var_result := EXPR_NIL
	for j in 0 ..< ctor.num_fields {
		cn := expr_get(k, cur)
		if cn.kind != .ForallE {
			return EXPR_NIL, fmt.tprintf("projection: constructor %s type malformed (fields)", env_name_str(k.env, ctor.name_id))
		}
		if j <= pidx && scrut_is_prop && !is_prop_type(k, ExprId(cn.b)) {
			return EXPR_NIL, fmt.tprintf("projection %s.%d: cannot project non-Prop field from Prop inductive", struct_name, pidx)
		}
		if j == pidx { var_result = ExprId(cn.b) }
		cur = instantiate(k, ExprId(cn.c), k_mk_proj(k, struct_id, j, scrut))
	}
	if var_result == EXPR_NIL {
		return EXPR_NIL, fmt.tprintf("projection index %d out of range", pidx)
	}
	if !infer_only {
		eq, derr := is_def_eq(k, cur, w)
		if derr != "" { return EXPR_NIL, derr }
		if !eq {
			return EXPR_NIL, fmt.tprintf("projection: constructor result %s does not match scrutinee type %s", expr_repr(k, cur), expr_repr(k, w))
		}
	}
	return var_result, ""
}

// ---------- Definitional Equality ----------

head_const_decl :: proc(k: ^Kernel, e: ExprId) -> (^Decl, bool) {
	cur := e
	for cur != EXPR_NIL {
		n := expr_get(k, cur)
		if n.kind == .App {
			cur = ExprId(n.a)
			continue
		}
		if n.kind == .Const {
			return env_get_id(k.env, NameId(n.a))
		}
		return nil, false
	}
	return nil, false
}

try_structure_eta :: proc(k: ^Kernel, a, b_: ExprId) -> (bool, bool, string) {
	ty_a, ea := infer_type_only(k, a)
	if ea != "" { return false, false, "" }
	ty_b, eb := infer_type_only(k, b_)
	if eb != "" { return false, false, "" }
	prev := k.in_struct_eta
	k.in_struct_eta = true
	eq_t, derr := is_def_eq(k, ty_a, ty_b)
	k.in_struct_eta = prev
	if derr != "" || !eq_t { return false, false, "" }
	wa, werr := whnf(k, ty_a)
	if werr != "" { return false, false, "" }
	sbuf: [32]ExprId
	head, _ := collect_spine(k, wa, sbuf[:])
	hn := expr_get(k, head)
	if hn.kind != .Const { return false, false, "" }
	ind_id := NameId(hn.a)
	ind, iok := env_get_id(k.env, ind_id)
	if !iok || !ind.is_nonrec_single_ctor { return false, false, "" }
	ctor, cok := env_get_id(k.env, ind.ctor_ids[0])
	if !cok || ctor.kind != .Ctor { return false, false, "" }

	pair := [2]ExprId{a, b_}
	ctor_side := false
	for e in pair {
		nf, nerr := whnf(k, e)
		if nerr != "" { return false, false, "" }
		fbuf: [32]ExprId
		fh, _ := collect_spine(k, nf, fbuf[:])
		fhn := expr_get(k, fh)
		if fhn.kind == .Const {
			fd, fok := env_get_id(k.env, NameId(fhn.a))
			if fok && fd.kind == .Ctor && fd.ind_id == ind_id {
				ctor_side = true
				break
			}
		}
	}
	if !ctor_side { return false, false, "" }
	for i in 0 ..< ctor.num_fields {
		pa := k_mk_proj(k, ind_id, i, a)
		pb := k_mk_proj(k, ind_id, i, b_)
		feq, ferr := is_def_eq(k, pa, pb)
		if ferr != "" { return false, true, ferr }
		if !feq { return false, true, "" }
	}
	return true, true, ""
}

is_full_app :: proc(k: ^Kernel, e: ExprId) -> bool {
	cur := e
	arg_count := 0
	for cur != EXPR_NIL {
		n := expr_get(k, cur)
		if n.kind == .App {
			arg_count += 1
			cur = ExprId(n.a)
			continue
		}
		if n.kind == .Const {
			d, ok := env_get_id(k.env, NameId(n.a))
			return ok && int(d.arity) <= arg_count
		}
		return false
	}
	return false
}

nat_headish :: proc(k: ^Kernel, e: ExprId) -> bool {
	if e == EXPR_NIL { return false }
	cur := e
	for cur != EXPR_NIL {
		n := expr_get(k, cur)
		if n.kind == .LitNat { return true }
		if n.kind == .App {
			cur = ExprId(n.a)
			continue
		}
		if n.kind == .Const {
			cid := NameId(n.a)
			ids := &k.env.ids
			return cid == ids.nat_succ || cid == ids.nat_zero ||
				cid == ids.nat_add || cid == ids.nat_mul || cid == ids.nat_sub ||
				cid == ids.nat_div || cid == ids.nat_mod || cid == ids.nat_pow ||
				cid == ids.nat_land || cid == ids.nat_lor || cid == ids.nat_xor ||
				cid == ids.nat_shiftLeft || cid == ids.nat_shiftRight
		}
		return false
	}
	return false
}

defeq_cache_key :: #force_inline proc(k: ^Kernel, a, b: ExprId) -> u64 {
	lo := u32(a) < u32(b) ? u32(a) : u32(b)
	hi := u32(a) < u32(b) ? u32(b) : u32(a)
	flags: u64 = 0
	if k.in_struct_eta { flags |= (1 << 62) }
	return (u64(lo) | (u64(hi) << 32)) ~ flags
}

is_def_eq :: proc(k: ^Kernel, a_in, b_in: ExprId) -> (bool, string) {
	if a_in == b_in && a_in != EXPR_NIL { return true, "" }
	if a_in == EXPR_NIL || b_in == EXPR_NIL { return is_def_eq_impl(k, a_in, b_in) }
	key := defeq_cache_key(k, a_in, b_in)
	if eq, hit := flat_u64_get(&k.defeq_cache, key); hit { return eq, "" }
	if k.depth > KERNEL_DEPTH_LIMIT { return false, "defeq recursion depth exceeded" }
	k.depth += 1
	eq, err := is_def_eq_impl(k, a_in, b_in)
	k.depth -= 1
	if err == "" {
		flat_u64_put(&k.defeq_cache, key, eq)
	}
	return eq, err
}

is_prop_type :: proc(k: ^Kernel, ty: ExprId) -> bool {
	t_ty, err := infer_type_only(k, ty)
	if err != "" { return false }
	w, werr := whnf(k, t_ty)
	if werr != "" { return false }
	wn := expr_get(k, w)
	return wn.kind == .Sort && LevelId(wn.a) == LEVEL_ZERO
}

is_def_eq_impl :: proc(k: ^Kernel, a_in, b_in: ExprId) -> (bool, string) {
	if a_in == EXPR_NIL || b_in == EXPR_NIL { return false, "is_def_eq on nil expression" }
	if serr := kernel_step(k); serr != "" { return false, serr }
	if a_in == b_in { return true, "" }

	// Fast syntactic checks for non-proof-irrelevant pairs before whnf/infer_type.
	na := expr_get(k, a_in)
	nb := expr_get(k, b_in)
	if na.kind == .Sort && nb.kind == .Sort {
		return level_equiv(k, LevelId(na.a), LevelId(nb.a)), ""
	}
	if na.kind == .LitNat && nb.kind == .LitNat { return false, "" }
	if na.kind == .LitStr && nb.kind == .LitStr {
		return litstr_get(k, na.a) == litstr_get(k, nb.a), ""
	}
	if na.kind == .ForallE && nb.kind == .ForallE {
		eqd, derr := is_def_eq(k, ExprId(na.b), ExprId(nb.b))
		if derr != "" || !eqd { return false, derr }
		saved := len(k.local.stack)
		fid := local_push(&k.local, ExprId(na.b), EXPR_NIL)
		fv := k_mk_fvar(k, fid)
		eqb, berr2 := is_def_eq(k, instantiate(k, ExprId(na.c), fv), instantiate(k, ExprId(nb.c), fv))
		local_pop_to(&k.local, saved)
		return eqb, berr2
	}

	// Whnf without delta.
	an, aerr := whnf_no_delta(k, a_in)
	if aerr != "" { return false, aerr }
	bn, berr := whnf_no_delta(k, b_in)
	if berr != "" { return false, berr }
	if an == bn { return true, "" }

	ann := expr_get(k, an)
	bnn := expr_get(k, bn)
	if ann.kind == .Sort && bnn.kind == .Sort {
		return level_equiv(k, LevelId(ann.a), LevelId(bnn.a)), ""
	}
	if ann.kind == .LitNat && bnn.kind == .LitNat { return false, "" }
	if ann.kind == .LitStr && bnn.kind == .LitStr {
		return litstr_get(k, ann.a) == litstr_get(k, bnn.a), ""
	}
	if ann.kind == .ForallE && bnn.kind == .ForallE {
		eqd, derr := is_def_eq(k, ExprId(ann.b), ExprId(bnn.b))
		if derr != "" || !eqd { return false, derr }
		saved := len(k.local.stack)
		fid := local_push(&k.local, ExprId(ann.b), EXPR_NIL)
		fv := k_mk_fvar(k, fid)
		eqb, berr2 := is_def_eq(k, instantiate(k, ExprId(ann.c), fv), instantiate(k, ExprId(bnn.c), fv))
		local_pop_to(&k.local, saved)
		return eqb, berr2
	}

	// Guarded numeral cross-check (only when at least one side looks numeral-headed).
	if nat_headish(k, an) || nat_headish(k, bn) {
		if n1, oka := expr_to_nat_val(k, an); oka {
			if n2, okb := expr_to_nat_val(k, bn); okb && nat_val_eq(n1, n2) { return true, "" }
		}
	}

	// Short-circuiting proof irrelevance: bail immediately if an's type is not in Prop.
	if ann.kind != .Sort && bnn.kind != .Sort &&
	   ann.kind != .ForallE && bnn.kind != .ForallE &&
	   ann.kind != .LitNat && bnn.kind != .LitNat &&
	   ann.kind != .LitStr && bnn.kind != .LitStr {
		ty_a, ea := infer_type_only(k, an)
		if ea == "" && is_prop_type(k, ty_a) {
			ty_b, eb := infer_type_only(k, bn)
			if eb == "" && is_prop_type(k, ty_b) {
				eq, derr := is_def_eq(k, ty_a, ty_b)
				if derr == "" && eq { return true, "" }
			}
		}
	}

	// Both Lam.
	if ann.kind == .Lam && bnn.kind == .Lam {
		eqd, derr := is_def_eq(k, ExprId(ann.b), ExprId(bnn.b))
		if derr != "" || !eqd { return false, derr }
		saved := len(k.local.stack)
		fid := local_push(&k.local, ExprId(ann.b), EXPR_NIL)
		fv := k_mk_fvar(k, fid)
		eqb, berr2 := is_def_eq(k, instantiate(k, ExprId(ann.c), fv), instantiate(k, ExprId(bnn.c), fv))
		local_pop_to(&k.local, saved)
		return eqb, berr2
	}

	// Eta: Lam vs non-Lam with Pi type.
	if ann.kind == .Lam || bnn.kind == .Lam {
		if ann.kind == .ForallE || bnn.kind == .ForallE { return false, "" }
		lam := ann
		other := bn
		if bnn.kind == .Lam { lam = bnn; other = an }
		oty, oerr := infer_type_only(k, other)
		if oerr != "" { return false, "" }
		ow, werr := whnf(k, oty)
		if werr != "" { return false, werr }
		if expr_get(k, ow).kind != .ForallE { return false, "" }
		saved := len(k.local.stack)
		fid := local_push(&k.local, ExprId(lam.b), EXPR_NIL)
		fv := k_mk_fvar(k, fid)
		eq, eerr := is_def_eq(k, instantiate(k, ExprId(lam.c), fv), k_mk_app(k, other, fv))
		local_pop_to(&k.local, saved)
		return eq, eerr
	}

	// Same-kind head comparison.
	if ann.kind == bnn.kind {
		switch ann.kind {
		case .Sort:
			return level_equiv(k, LevelId(ann.a), LevelId(bnn.a)), ""
		case .FVar:
			return ann.a == bnn.a, ""
		case .BVar:
			return ann.a == bnn.a, ""
		case .Const:
			if ann.a == bnn.a {
				al := const_lvls_slice(k, ann)
				bl := const_lvls_slice(k, bnn)
				if len(al) != len(bl) { return false, "" }
				for i in 0 ..< len(al) {
					if !level_equiv(k, al[i], bl[i]) { return false, "" }
				}
				return true, ""
			}
			// differing constants: fall through to lazy delta below
		case .App:
			sbuf_a: [64]ExprId
			sbuf_b: [64]ExprId
			ha, args_a := collect_spine(k, an, sbuf_a[:])
			hb, args_b := collect_spine(k, bn, sbuf_b[:])
			same_head := false
			if ha == hb {
				same_head = true
			} else {
				han := expr_get(k, ha)
				hbn := expr_get(k, hb)
				if han.kind == .Const && hbn.kind == .Const {
					if han.a == hbn.a {
						al := const_lvls_slice(k, han)
						bl := const_lvls_slice(k, hbn)
						if len(al) == len(bl) {
							same_head = true
							for i in 0 ..< len(al) {
								if !level_equiv(k, al[i], bl[i]) { same_head = false; break }
							}
						}
					}
				} else if len(args_a) == len(args_b) {
					eqh, herr := is_def_eq(k, ha, hb)
					if herr != "" { return false, herr }
					same_head = eqh
				}
			}
			if same_head && len(args_a) == len(args_b) {
				all_eq := true
				for i in 0 ..< len(args_a) {
					eqa, aerr2 := is_def_eq(k, args_a[i], args_b[i])
					if aerr2 != "" { return false, aerr2 }
					if !eqa { all_eq = false; break }
				}
				if all_eq { return true, "" }
				if is_full_app(k, an) {
					wa, werr1 := whnf(k, an)
					if werr1 != "" { return false, werr1 }
					wb, werr2 := whnf(k, bn)
					if werr2 != "" { return false, werr2 }
					if wa != an || wb != bn {
						eqr, errr := is_def_eq(k, wa, wb)
						if errr != "" { return false, errr }
						if eqr { return true, "" }
					} else {
						return false, ""
					}
				} else {
					return false, ""
				}
			} else if is_full_app(k, an) {
				wa, werr1 := whnf(k, an)
				if werr1 != "" { return false, werr1 }
				wb, werr2 := whnf(k, bn)
				if werr2 != "" { return false, werr2 }
				if wa != an || wb != bn {
					eqr, errr := is_def_eq(k, wa, wb)
					if errr != "" { return false, errr }
					if eqr { return true, "" }
				}
			}
			return try_lazy_delta(k, a_in, b_in, an, bn)
		case .Proj:
			if ann.a != bnn.a || ann.b != bnn.b { return false, "" }
			return is_def_eq(k, ExprId(ann.c), ExprId(bnn.c))
		case .LitNat:
			return ann.c == bnn.c && ann.a == bnn.a && ann.b == bnn.b, ""
		case .LitStr:
			return litstr_get(k, ann.a) == litstr_get(k, bnn.a), ""
		case .LetE:
			eq1, e1 := is_def_eq(k, ExprId(ann.b), ExprId(bnn.b))
			if e1 != "" || !eq1 { return eq1, e1 }
			eq2, e2 := is_def_eq(k, ExprId(ann.c), ExprId(bnn.c))
			if e2 != "" || !eq2 { return eq2, e2 }
			return is_def_eq(k, ExprId(ann.d), ExprId(bnn.d))
		case .Lam, .ForallE:
			return false, ""
		}
	}

	if ann.kind == .LitStr && bnn.kind != .LitStr {
		if exp, ok := k_litstr_to_expr(k, litstr_get(k, ann.a)); ok {
			return is_def_eq(k, exp, bn)
		}
	}
	if bnn.kind == .LitStr && ann.kind != .LitStr {
		if exp, ok := k_litstr_to_expr(k, litstr_get(k, bnn.a)); ok {
			return is_def_eq(k, an, exp)
		}
	}

	if !k.in_struct_eta {
		eqs, applicable, serr := try_structure_eta(k, a_in, b_in)
		if serr != "" { return false, serr }
		if applicable { return eqs, "" }
	}

	return try_lazy_delta(k, a_in, b_in, an, bn)
}

try_lazy_delta :: proc(k: ^Kernel, a_in, b_in, an, bn: ExprId) -> (bool, string) {
	da, oka := head_const_decl(k, an)
	db, okb := head_const_decl(k, bn)
	ua := oka && da.kind == .Def && da.value != EXPR_NIL
	ub := okb && db.kind == .Def && db.value != EXPR_NIL
	if !ua && !ub { return false, "" }
	if ua && ub {
		ea, ea_ok, ea_err := delta_unfold(k, an)
		if ea_err != "" { return false, ea_err }
		eb, eb_ok, eb_err := delta_unfold(k, bn)
		if eb_err != "" { return false, eb_err }
		if ea_ok && eb_ok { return is_def_eq(k, ea, eb) }
		return false, ""
	}
	if ua {
		ea, ea_ok, ea_err := delta_unfold(k, an)
		if ea_err != "" { return false, ea_err }
		if ea_ok { return is_def_eq(k, ea, b_in) }
	}
	if ub {
		eb, eb_ok, eb_err := delta_unfold(k, bn)
		if eb_err != "" { return false, eb_err }
		if eb_ok { return is_def_eq(k, a_in, eb) }
	}
	return false, ""
}

// ---------- Declaration Checking & Parallel Env Replay ----------

is_whitelisted_axiom :: proc(ids: ^Builtin_Ids, id: NameId) -> bool {
	return id == ids.propext || id == ids.classical_choice || id == ids.quot_sound
}

check_level_params_ok :: proc(k: ^Kernel, l: LevelId, params: []NameId) -> string {
	n := level_get(k, l)
	if !n.has_param { return "" }
	switch n.kind {
	case .Zero:
		return ""
	case .Param:
		pid := NameId(n.a)
		for p in params {
			if p == pid { return "" }
		}
		return fmt.tprintf("undeclared universe parameter %s", env_name_str(k.env, pid))
	case .Succ:
		return check_level_params_ok(k, LevelId(n.a), params)
	case .Max, .IMax:
		if err := check_level_params_ok(k, LevelId(n.a), params); err != "" { return err }
		return check_level_params_ok(k, LevelId(n.b), params)
	}
	return ""
}

validate_decl_dag :: proc(k: ^Kernel, d: ^Decl, root: ExprId, allow_rec_self: bool) -> string {
	if root == EXPR_NIL { return "" }
	k.dag_gen += 1
	if k.dag_gen == 0 {
		for &g in k.dag_seen_gen { g = 0 }
		k.dag_gen = 1
	}

	walk :: proc(k: ^Kernel, d: ^Decl, id: ExprId, allow_rec_self: bool) -> string {
		if id == EXPR_NIL { return "" }
		idx := int(id)
		if len(k.dag_seen_gen) <= idx {
			resize(&k.dag_seen_gen, max(idx + 1, len(k.env.base_exprs)))
		}
		if k.dag_seen_gen[idx] == k.dag_gen { return "" }
		k.dag_seen_gen[idx] = k.dag_gen

		n := expr_get(k, id)
		switch n.kind {
		case .BVar, .FVar, .LitNat, .LitStr:
			return ""
		case .Sort:
			return check_level_params_ok(k, LevelId(n.a), d.level_params)
		case .Const:
			cid := NameId(n.a)
			for lv in const_lvls_slice(k, n) {
				if err := check_level_params_ok(k, lv, d.level_params); err != "" { return err }
			}
			target, ok := env_get_id(k.env, cid)
			if !ok {
				return fmt.tprintf("unknown constant %s", env_name_str(k.env, cid))
			}
			if d.order_idx >= 0 && target.order_idx >= 0 {
				allowed := target.order_idx < d.order_idx
				if !allowed && d.kind == .Ctor && target.name_id == d.ind_id {
					allowed = true
				}
				if !allowed && d.kind == .Recursor {
					if target.name_id == d.rec_ind_id ||
					   (target.kind == .Ctor && target.ind_id == d.rec_ind_id) ||
					   (allow_rec_self && target.name_id == d.name_id) {
						allowed = true
					}
				}
				if !allowed {
					return fmt.tprintf("cyclic or out-of-order reference to %s", env_name_str(k.env, cid))
				}
			}
			return ""
		case .App:
			if err := walk(k, d, ExprId(n.a), allow_rec_self); err != "" { return err }
			return walk(k, d, ExprId(n.b), allow_rec_self)
		case .Lam, .ForallE:
			if err := walk(k, d, ExprId(n.b), allow_rec_self); err != "" { return err }
			return walk(k, d, ExprId(n.c), allow_rec_self)
		case .LetE:
			if err := walk(k, d, ExprId(n.b), allow_rec_self); err != "" { return err }
			if err := walk(k, d, ExprId(n.c), allow_rec_self); err != "" { return err }
			return walk(k, d, ExprId(n.d), allow_rec_self)
		case .Proj:
			sname := NameId(n.a)
			if target, ok := env_get_id(k.env, sname); ok && d.order_idx >= 0 && target.order_idx >= 0 && target.order_idx >= d.order_idx {
				return fmt.tprintf("cyclic or out-of-order projection %s", env_name_str(k.env, sname))
			}
			return walk(k, d, ExprId(n.c), allow_rec_self)
		}
		return ""
	}
	return walk(k, d, root, allow_rec_self)
}

expr_has_const :: proc(k: ^Kernel, e: ExprId, target: NameId) -> bool {
	if e == EXPR_NIL { return false }
	n := expr_get(k, e)
	switch n.kind {
	case .Const:
		return NameId(n.a) == target
	case .App:
		return expr_has_const(k, ExprId(n.a), target) || expr_has_const(k, ExprId(n.b), target)
	case .Lam, .ForallE:
		return expr_has_const(k, ExprId(n.b), target) || expr_has_const(k, ExprId(n.c), target)
	case .LetE:
		return expr_has_const(k, ExprId(n.b), target) || expr_has_const(k, ExprId(n.c), target) || expr_has_const(k, ExprId(n.d), target)
	case .Proj:
		return expr_has_const(k, ExprId(n.c), target)
	case .BVar, .FVar, .Sort, .LitNat, .LitStr:
		return false
	}
	return false
}

expr_has_fvar :: proc(k: ^Kernel, e: ExprId, fid: u32) -> bool {
	if e == EXPR_NIL { return false }
	n := expr_get(k, e)
	if .Has_FVar not_in n.flags { return false }
	switch n.kind {
	case .FVar:
		return n.a == fid
	case .App:
		return expr_has_fvar(k, ExprId(n.a), fid) || expr_has_fvar(k, ExprId(n.b), fid)
	case .Lam, .ForallE:
		return expr_has_fvar(k, ExprId(n.b), fid) || expr_has_fvar(k, ExprId(n.c), fid)
	case .LetE:
		return expr_has_fvar(k, ExprId(n.b), fid) || expr_has_fvar(k, ExprId(n.c), fid) || expr_has_fvar(k, ExprId(n.d), fid)
	case .Proj:
		return expr_has_fvar(k, ExprId(n.c), fid)
	case .BVar, .Sort, .Const, .LitNat, .LitStr:
		return false
	}
	return false
}

check_strict_positivity :: proc(k: ^Kernel, t: ExprId, ind_id: NameId, active: []NameId = nil) -> bool {
	if !expr_has_const(k, t, ind_id) { return true }
	if len(active) > 16 { return false }
	w, err := whnf(k, t)
	if err != "" { return false }
	if !expr_has_const(k, w, ind_id) { return true }

	saved := len(k.local.stack)
	defer local_pop_to(&k.local, saved)

	cur := w
	for {
		cn := expr_get(k, cur)
		if cn.kind != .ForallE { break }
		if expr_has_const(k, ExprId(cn.b), ind_id) { return false }
		dom_w, dwerr := whnf(k, ExprId(cn.b))
		if dwerr == "" && expr_has_const(k, dom_w, ind_id) { return false }
		fid := local_push(&k.local, ExprId(cn.b), EXPR_NIL)
		cur, err = whnf(k, instantiate(k, ExprId(cn.c), k_mk_fvar(k, fid)))
		if err != "" { return false }
	}
	if !expr_has_const(k, cur, ind_id) { return true }
	sbuf: [64]ExprId
	head, args := collect_spine(k, cur, sbuf[:])
	hn := expr_get(k, head)
	if hn.kind != .Const { return false }
	hid := NameId(hn.a)
	if hid == ind_id {
		for a in args {
			if expr_has_const(k, a, ind_id) { return false }
		}
		return true
	}
	jd, jok := env_get_id(k.env, hid)
	if !jok || jd.kind != .Inductive { return false }
	if len(args) < int(jd.num_params) { return false }
	for idx_arg in args[int(jd.num_params):] {
		if expr_has_const(k, idx_arg, ind_id) { return false }
	}
	for prev in active {
		if prev == hid {
			for p_arg in args[:int(jd.num_params)] {
				if !check_strict_positivity(k, p_arg, ind_id, active) { return false }
			}
			return true
		}
	}
	next_active := make([]NameId, len(active) + 1, context.temp_allocator)
	copy(next_active, active)
	next_active[len(active)] = hid
	lbuf: [16]LevelId
	hlvls := copy_const_lvls(k, hn, lbuf[:])
	for cid in jd.ctor_ids {
		cd, cok := env_get_id(k.env, cid)
		if !cok || cd.kind != .Ctor { return false }
		if len(hlvls) != len(cd.level_params) { return false }
		saved_c := len(k.local.stack)
		c_cur := instantiate_level_params(k, cd.type, cd.level_params, hlvls)
		for p_i in 0 ..< int(jd.num_params) {
			cn := expr_get(k, c_cur)
			if cn.kind != .ForallE { local_pop_to(&k.local, saved_c); return false }
			c_cur = instantiate(k, ExprId(cn.c), args[p_i])
		}
		for _ in 0 ..< int(cd.num_fields) {
			cn := expr_get(k, c_cur)
			if cn.kind != .ForallE { local_pop_to(&k.local, saved_c); return false }
			ft := ExprId(cn.b)
			if !check_strict_positivity(k, ft, ind_id, next_active) {
				local_pop_to(&k.local, saved_c)
				return false
			}
			fid := local_push(&k.local, ft, EXPR_NIL)
			c_cur = instantiate(k, ExprId(cn.c), k_mk_fvar(k, fid))
		}
		local_pop_to(&k.local, saved_c)
	}
	return true
}

check_whitelisted_axiom_type :: proc(k: ^Kernel, d: ^Decl) -> string {
	ids := &k.env.ids
	dname := env_name_str(k.env, d.name_id)
	sort0 := k_mk_sort(k, LEVEL_ZERO)

	if d.name_id == ids.propext {
		if len(d.level_params) != 0 {
			return "axiom propext must have 0 universe parameters"
		}
		iff_d, iok := env_get_id(k.env, ids.iff)
		if !iok || iff_d.kind != .Inductive || len(iff_d.level_params) != 0 || iff_d.num_params != 2 || iff_d.num_indices != 0 || len(iff_d.ctor_ids) != 1 || (d.order_idx >= 0 && iff_d.order_idx >= d.order_idx) {
			return "axiom propext: invalid or missing canonical Iff inductive"
		}
		iff_exp_ty := k_mk_forall(k, env_intern_name(k.env, "a"), sort0, k_mk_forall(k, env_intern_name(k.env, "b"), sort0, sort0))
		eq_i, derr0 := is_def_eq(k, iff_d.type, iff_exp_ty)
		if derr0 != "" || !eq_i { return "axiom propext: non-canonical Iff type" }

		iff_ctor, cok := env_get_id(k.env, iff_d.ctor_ids[0])
		if !cok || iff_ctor.kind != .Ctor || iff_ctor.ind_id != ids.iff || iff_ctor.num_fields != 2 || len(iff_ctor.level_params) != 0 {
			return "axiom propext: non-canonical Iff constructor"
		}
		iff_ab := k_app_spine(k, k_mk_const(k, ids.iff), []ExprId{k_mk_bvar(k, 1), k_mk_bvar(k, 0)})
		eq_ab := k_app_spine(k, k_mk_const(k, ids.eq, []LevelId{LEVEL_ONE}), []ExprId{sort0, k_mk_bvar(k, 2), k_mk_bvar(k, 1)})
		exp_ty := k_mk_forall(k, env_intern_name(k.env, "a"), sort0,
			k_mk_forall(k, env_intern_name(k.env, "b"), sort0,
				k_mk_forall(k, env_intern_name(k.env, "h"), iff_ab, eq_ab)))
		eq, derr := is_def_eq(k, d.type, exp_ty)
		if derr != "" { return derr }
		if !eq {
			return fmt.tprintf("axiom propext type mismatch: got %s", expr_repr(k, d.type))
		}
		return ""
	}

	if d.name_id == ids.classical_choice {
		if len(d.level_params) != 1 {
			return "axiom Classical.choice must have 1 universe parameter"
		}
		u := k_level_param(k, d.level_params[0])
		ne_d, nok := env_get_id(k.env, ids.nonempty)
		if !nok || ne_d.kind != .Inductive || len(ne_d.level_params) != 1 || ne_d.num_params != 1 || ne_d.num_indices != 0 || len(ne_d.ctor_ids) != 1 || (d.order_idx >= 0 && ne_d.order_idx >= d.order_idx) {
			return "axiom Classical.choice: invalid or missing canonical Nonempty inductive"
		}
		u_ne := k_level_param(k, ne_d.level_params[0])
		ne_exp_ty := k_mk_forall(k, env_intern_name(k.env, "α"), k_mk_sort(k, u_ne), sort0)
		eq_ne, derr0 := is_def_eq(k, ne_d.type, ne_exp_ty)
		if derr0 != "" || !eq_ne { return "axiom Classical.choice: non-canonical Nonempty type" }
		ne_ctor, cok := env_get_id(k.env, ne_d.ctor_ids[0])
		if !cok || ne_ctor.kind != .Ctor || ne_ctor.ind_id != ids.nonempty || ne_ctor.num_fields != 1 || len(ne_ctor.level_params) != 1 {
			return "axiom Classical.choice: non-canonical Nonempty constructor"
		}

		ne_a := k_app_spine(k, k_mk_const(k, ids.nonempty, []LevelId{u}), []ExprId{k_mk_bvar(k, 0)})
		exp_ty := k_mk_forall(k, env_intern_name(k.env, "α"), k_mk_sort(k, u),
			k_mk_forall(k, env_intern_name(k.env, "h"), ne_a, k_mk_bvar(k, 1)))
		eq, derr := is_def_eq(k, d.type, exp_ty)
		if derr != "" { return derr }
		if !eq {
			return fmt.tprintf("axiom %s type mismatch: got %s", dname, expr_repr(k, d.type))
		}
		return ""
	}

	if d.name_id == ids.quot_sound {
		if len(d.level_params) != 1 {
			return "axiom Quot.sound must have 1 universe parameter"
		}
		u := k_level_param(k, d.level_params[0])
		r_ty := k_mk_forall(k, env_intern_name(k.env, "a"), k_mk_bvar(k, 0),
			k_mk_forall(k, env_intern_name(k.env, "b"), k_mk_bvar(k, 1), sort0))
		q_app := k_app_spine(k, k_mk_const(k, ids.quot, []LevelId{u}), []ExprId{k_mk_bvar(k, 4), k_mk_bvar(k, 3)})
		mka := k_app_spine(k, k_mk_const(k, ids.quot_mk, []LevelId{u}), []ExprId{k_mk_bvar(k, 4), k_mk_bvar(k, 3), k_mk_bvar(k, 2)})
		mkb := k_app_spine(k, k_mk_const(k, ids.quot_mk, []LevelId{u}), []ExprId{k_mk_bvar(k, 4), k_mk_bvar(k, 3), k_mk_bvar(k, 1)})
		eq_q := k_app_spine(k, k_mk_const(k, ids.eq, []LevelId{u}), []ExprId{q_app, mka, mkb})
		r_ab := k_app_spine(k, k_mk_bvar(k, 2), []ExprId{k_mk_bvar(k, 1), k_mk_bvar(k, 0)})
		exp_ty := k_mk_forall(k, env_intern_name(k.env, "α"), k_mk_sort(k, u),
			k_mk_forall(k, env_intern_name(k.env, "r"), r_ty,
				k_mk_forall(k, env_intern_name(k.env, "a"), k_mk_bvar(k, 1),
					k_mk_forall(k, env_intern_name(k.env, "b"), k_mk_bvar(k, 2),
						k_mk_forall(k, env_intern_name(k.env, "h"), r_ab, eq_q)))))
		eq, derr := is_def_eq(k, d.type, exp_ty)
		if derr != "" { return derr }
		if !eq {
			return fmt.tprintf("axiom Quot.sound type mismatch: got %s", expr_repr(k, d.type))
		}
		return ""
	}
	return fmt.tprintf("disallowed axiom %s", dname)
}

recursor_cd_lvls :: proc(k: ^Kernel, d, cd: ^Decl) -> ([]LevelId, bool) {
	if len(cd.level_params) == 0 { return nil, true }
	off := len(d.level_params) - len(cd.level_params)
	if off < 0 { return nil, false }
	out := make([]LevelId, len(cd.level_params), context.temp_allocator)
	for ci in 0 ..< len(cd.level_params) {
		out[ci] = k_level_param(k, d.level_params[off + ci])
	}
	return out, true
}

check_recursor_rules :: proc(k: ^Kernel, d, ind: ^Decl) -> string {
	dname := env_name_str(k.env, d.name_id)
	ind_rest, serr := strip_binders(k, ind.type, ind.num_params + ind.num_indices)
	if serr != "" && ind.num_params + ind.num_indices > 0 { return serr }
	ind_sort, isort_err := ensure_sort(k, ind_rest)
	if isort_err != "" { return isort_err }

	if len(d.rules) != len(ind.ctor_ids) {
		return fmt.tprintf("recursor %s: rule count %d != inductive ctor count %d", dname, len(d.rules), len(ind.ctor_ids))
	}
	for i in 0 ..< len(d.rules) {
		for j in i + 1 ..< len(d.rules) {
			if d.rules[i].ctor_id == d.rules[j].ctor_id {
				return fmt.tprintf("recursor %s: duplicate rule for constructor %s", dname, env_name_str(k.env, d.rules[i].ctor_id))
			}
		}
	}
	if d.k_flag {
		if ind_sort != LEVEL_ZERO || len(ind.ctor_ids) != 1 {
			return fmt.tprintf("recursor %s: invalid K-flag on non-Prop or multi-ctor inductive", dname)
		}
		cd, cok := env_get_id(k.env, ind.ctor_ids[0])
		if !cok || cd.num_fields != 0 {
			return fmt.tprintf("recursor %s: invalid K-flag on constructor with fields", dname)
		}
	}

	// Push recursor telescope [params, motives, minors, indices, major] and check Prop->Type large elimination.
	saved := len(k.local.stack)
	defer local_pop_to(&k.local, saved)
	expected := d.num_params + d.num_motives + d.num_minors + d.num_indices + 1
	spine_fvars := make([]ExprId, int(expected), context.temp_allocator)
	cur := d.type
	motive_sort := LEVEL_ZERO
	has_motive_sort := false
	for i in 0 ..< int(expected) {
		cn := expr_get(k, cur)
		if cn.kind != .ForallE {
			return fmt.tprintf("recursor %s: expected binder #%d", dname, i)
		}
		dom := ExprId(cn.b)
		if i == int(d.num_params) && d.num_motives == 1 {
			ms_rest, mserr := strip_binders(k, dom, ind.num_indices + 1)
			if mserr == "" {
				if ms, serr2 := ensure_sort(k, ms_rest); serr2 == "" {
					motive_sort = ms
					has_motive_sort = true
				}
			}
		}
		fid := local_push(&k.local, dom, EXPR_NIL)
		fv := k_mk_fvar(k, fid)
		spine_fvars[i] = fv
		cur = instantiate(k, ExprId(cn.c), fv)
	}

	if ind_sort == LEVEL_ZERO && d.num_motives == 1 && has_motive_sort && motive_sort != LEVEL_ZERO {
		if len(ind.ctor_ids) > 1 {
			return fmt.tprintf("recursor %s: large elimination from multi-ctor Prop inductive %s is unsound", dname, env_name_str(k.env, ind.name_id))
		}
		if len(ind.ctor_ids) == 1 {
			cd, cok := env_get_id(k.env, ind.ctor_ids[0])
			if !cok { return fmt.tprintf("recursor %s: missing ctor", dname) }
			saved_c := len(k.local.stack)
			cd_lvls, lok := recursor_cd_lvls(k, d, cd)
			if !lok { local_pop_to(&k.local, saved_c); return fmt.tprintf("recursor %s: ctor level mismatch", dname) }
			c_cur := instantiate_level_params(k, cd.type, cd.level_params, cd_lvls)
			for p_i in 0 ..< int(ind.num_params) {
				cn := expr_get(k, c_cur)
				if cn.kind != .ForallE { local_pop_to(&k.local, saved_c); return fmt.tprintf("recursor %s: malformed ctor", dname) }
				c_cur = instantiate(k, ExprId(cn.c), spine_fvars[p_i])
			}
			fld_fids := make([]u32, int(cd.num_fields), context.temp_allocator)
			fld_tys := make([]ExprId, int(cd.num_fields), context.temp_allocator)
			for f_i in 0 ..< int(cd.num_fields) {
				cn := expr_get(k, c_cur)
				if cn.kind != .ForallE { local_pop_to(&k.local, saved_c); return fmt.tprintf("recursor %s: malformed ctor field", dname) }
				ft := ExprId(cn.b)
				fid := local_push(&k.local, ft, EXPR_NIL)
				fld_fids[f_i] = fid
				fld_tys[f_i] = ft
				c_cur = instantiate(k, ExprId(cn.c), k_mk_fvar(k, fid))
			}
			sbuf: [32]ExprId
			_, r_args := collect_spine(k, c_cur, sbuf[:])
			for f_i in 0 ..< int(cd.num_fields) {
				if !is_prop_type(k, fld_tys[f_i]) {
					in_idx := false
					if len(r_args) >= int(ind.num_params) {
						for idx_arg in r_args[int(ind.num_params):] {
							if expr_has_fvar(k, idx_arg, fld_fids[f_i]) {
								in_idx = true
								break
							}
						}
					}
					if !in_idx {
						local_pop_to(&k.local, saved_c)
						return fmt.tprintf("recursor %s: large elimination from non-subsingleton Prop inductive %s", dname, env_name_str(k.env, ind.name_id))
					}
				}
			}
			local_pop_to(&k.local, saved_c)
		}
	}

	// Verify each rule RHS type matches the motive applied to constructor indices & constructor term.
	for r in d.rules {
		if r.rhs == EXPR_NIL {
			if d.order_idx >= 0 {
				return fmt.tprintf("recursor %s: rule %s missing rhs", dname, env_name_str(k.env, r.ctor_id))
			}
			continue
		}
		if err := validate_decl_dag(k, d, r.rhs, true); err != "" {
			return fmt.tprintf("recursor %s rule %s: %s", dname, env_name_str(k.env, r.ctor_id), err)
		}
		cd, cok := env_get_id(k.env, r.ctor_id)
		if !cok { return fmt.tprintf("recursor %s: unknown ctor %s", dname, env_name_str(k.env, r.ctor_id)) }
		cd_lvls, lok := recursor_cd_lvls(k, d, cd)
		if !lok { return fmt.tprintf("recursor %s: ctor %s level mismatch", dname, env_name_str(k.env, r.ctor_id)) }
		saved_r := len(k.local.stack)
		c_cur := instantiate_level_params(k, cd.type, cd.level_params, cd_lvls)
		for p_i in 0 ..< int(ind.num_params) {
			cn := expr_get(k, c_cur)
			if cn.kind != .ForallE { local_pop_to(&k.local, saved_r); return fmt.tprintf("recursor %s: malformed ctor params", dname) }
			c_cur = instantiate(k, ExprId(cn.c), spine_fvars[p_i])
		}
		total_args := make([]ExprId, int(expected) + int(r.nfields), context.temp_allocator)
		copy(total_args[:int(expected)], spine_fvars)
		fld_start := int(expected)
		for f_i in 0 ..< int(r.nfields) {
			cn := expr_get(k, c_cur)
			if cn.kind != .ForallE { local_pop_to(&k.local, saved_r); return fmt.tprintf("recursor %s: malformed ctor fields", dname) }
			fid := local_push(&k.local, ExprId(cn.b), EXPR_NIL)
			fv := k_mk_fvar(k, fid)
			total_args[fld_start + f_i] = fv
			c_cur = instantiate(k, ExprId(cn.c), fv)
		}
		inst_rhs := instantiate_rev(k, r.rhs, total_args)
		prev_allow := k.allow_rec_self
		k.allow_rec_self = true
		rhs_ty, rerr := infer_type(k, inst_rhs)
		k.allow_rec_self = prev_allow
		if rerr != "" {
			local_pop_to(&k.local, saved_r)
			return fmt.tprintf("recursor %s rule %s rhs: %s", dname, env_name_str(k.env, r.ctor_id), rerr)
		}
		if d.num_motives == 1 {
			sbuf: [32]ExprId
			_, c_res_args := collect_spine(k, c_cur, sbuf[:])
			if len(c_res_args) < int(ind.num_params + ind.num_indices) {
				local_pop_to(&k.local, saved_r)
				return fmt.tprintf("recursor %s rule %s: ctor index arity mismatch", dname, env_name_str(k.env, r.ctor_id))
			}
			ctor_app := k_app_spine(k, k_mk_const(k, r.ctor_id, cd_lvls), spine_fvars[:int(ind.num_params)])
			ctor_app = k_app_spine(k, ctor_app, total_args[fld_start:])
			motive_app := k_app_spine(k, spine_fvars[int(d.num_params)], c_res_args[int(ind.num_params):])
			exp_ty := k_mk_app(k, motive_app, ctor_app)
			eq, derr := is_def_eq(k, rhs_ty, exp_ty)
			if derr != "" {
				local_pop_to(&k.local, saved_r)
				return fmt.tprintf("recursor %s rule %s rhs defeq: %s", dname, env_name_str(k.env, r.ctor_id), derr)
			}
			if !eq {
				msg := fmt.tprintf("recursor %s rule %s rhs type mismatch: got %s, expected %s", dname, env_name_str(k.env, r.ctor_id), expr_repr(k, rhs_ty), expr_repr(k, exp_ty))
				local_pop_to(&k.local, saved_r)
				return msg
			}
		}
		local_pop_to(&k.local, saved_r)
	}
	return ""
}

strip_binders :: proc(k: ^Kernel, ty: ExprId, count: u32) -> (ExprId, string) {
	cur := ty
	for _ in 0 ..< count {
		cn := expr_get(k, cur)
		if cur == EXPR_NIL || cn.kind != .ForallE {
			return EXPR_NIL, fmt.tprintf("expected %d Pi binders in %s", count, expr_repr(k, ty))
		}
		cur = ExprId(cn.c)
	}
	return cur, ""
}

check_decl :: proc(k: ^Kernel, d: ^Decl) -> string {
	if k.cached_env_ver != k.env.ver {
		kernel_sync_env(k)
	} else if len(k.scratch_exprs) > MAX_SCRATCH_EXPRS || k.local.next_id > MAX_SCRATCH_FVARS {
		kernel_reset_scratch(k)
	} else if len(k.local.stack) != 0 {
		local_ctx_reset(&k.local)
	}
	return check_decl_impl(k, d)
}

check_decl_impl :: proc(k: ^Kernel, d: ^Decl) -> string {
	if d == nil { return "nil declaration" }
	k.steps = 0
	k.cur_decl = d
	defer k.cur_decl = nil
	dname := env_name_str(k.env, d.name_id)

	for i in 0 ..< len(d.level_params) {
		for j in i + 1 ..< len(d.level_params) {
			if d.level_params[i] == d.level_params[j] {
				return fmt.tprintf("%s: duplicate universe parameter %s", dname, env_name_str(k.env, d.level_params[i]))
			}
		}
	}
	if err := validate_decl_dag(k, d, d.type, false); err != "" {
		return fmt.tprintf("%s type: %s", dname, err)
	}
	if err := validate_decl_dag(k, d, d.value, false); err != "" {
		return fmt.tprintf("%s value: %s", dname, err)
	}

	switch d.kind {
	case .Axiom:
		if !is_whitelisted_axiom(&k.env.ids, d.name_id) {
			return fmt.tprintf("disallowed axiom %s (whitelist: propext, Classical.choice, Quot.sound)", dname)
		}
		ty, err := infer_type(k, d.type)
		if err != "" { return fmt.tprintf("axiom %s type: %s", dname, err) }
		if _, serr := ensure_sort(k, ty); serr != "" {
			return fmt.tprintf("axiom %s type is not a sort: %s", dname, serr)
		}
		return check_whitelisted_axiom_type(k, d)
	case .Inductive:
		ty, err := infer_type(k, d.type)
		if err != "" { return fmt.tprintf("inductive %s type: %s", dname, err) }
		if _, serr := ensure_sort(k, ty); serr != "" {
			return fmt.tprintf("inductive %s type is not a sort: %s", dname, serr)
		}
		rest, serr := strip_binders(k, d.type, d.num_params + d.num_indices)
		if serr != "" && d.num_params + d.num_indices > 0 {
			return fmt.tprintf("inductive %s: %s", dname, serr)
		}
		if rest == EXPR_NIL || expr_get(k, rest).kind != .Sort {
			return fmt.tprintf("inductive %s: type after parameters is not a Sort", dname)
		}
		for cid in d.ctor_ids {
			cd, ok := env_get_id(k.env, cid)
			if !ok || cd.kind != .Ctor || cd.ind_id != d.name_id {
				return fmt.tprintf("inductive %s: constructor %s missing or mismatched", dname, env_name_str(k.env, cid))
			}
		}
		return ""
	case .Ctor:
		ty, err := infer_type(k, d.type)
		if err != "" { return fmt.tprintf("constructor %s type: %s", dname, err) }
		if _, serr := ensure_sort(k, ty); serr != "" {
			return fmt.tprintf("constructor %s type is not a sort: %s", dname, serr)
		}
		ind, iok := env_get_id(k.env, d.ind_id)
		if !iok || ind.kind != .Inductive {
			return fmt.tprintf("constructor %s: unknown inductive %s", dname, env_name_str(k.env, d.ind_id))
		}
		rest, serr := strip_binders(k, d.type, ind.num_params + d.num_fields)
		if serr != "" {
			return fmt.tprintf("constructor %s: %s", dname, serr)
		}
		sbuf: [32]ExprId
		head, sargs := collect_spine(k, rest, sbuf[:])
		hn := expr_get(k, head)
		if hn.kind != .Const || NameId(hn.a) != d.ind_id {
			return fmt.tprintf("constructor %s: result %s is not %s", dname, expr_repr(k, rest), env_name_str(k.env, d.ind_id))
		}
		if u32(len(sargs)) != ind.num_params + ind.num_indices {
			return fmt.tprintf("constructor %s: result arity mismatch", dname)
		}
		ind_rest, iserr := strip_binders(k, ind.type, ind.num_params + ind.num_indices)
		if iserr != "" && ind.num_params + ind.num_indices > 0 { return iserr }
		u_ind, uerr := ensure_sort(k, ind_rest)
		if uerr != "" { return uerr }
		saved := len(k.local.stack)
		defer local_pop_to(&k.local, saved)
		c_cur := d.type
		for i in 0 ..< int(ind.num_params + d.num_fields) {
			cn := expr_get(k, c_cur)
			if cn.kind != .ForallE { return fmt.tprintf("constructor %s: malformed binder", dname) }
			ft := ExprId(cn.b)
			if i >= int(ind.num_params) {
				if !check_strict_positivity(k, ft, d.ind_id) {
					return fmt.tprintf("constructor %s: non-strictly-positive occurrence of %s in %s", dname, env_name_str(k.env, d.ind_id), expr_repr(k, ft))
				}
				if u_ind != LEVEL_ZERO {
					ft_ty, fterr := infer_type_only(k, ft)
					if fterr != "" { return fmt.tprintf("constructor %s field sort: %s", dname, fterr) }
					u_f, fserr := ensure_sort(k, ft_ty)
					if fserr != "" { return fmt.tprintf("constructor %s field sort: %s", dname, fserr) }
					nf := level_norm(k, u_f)
					ni := level_norm(k, u_ind)
					if !level_leq(k, nf, ni) {
						return fmt.tprintf("constructor %s: field universe exceeds inductive universe %s", dname, env_name_str(k.env, d.ind_id))
					}
				}
			}
			fid := local_push(&k.local, ft, EXPR_NIL)
			c_cur = instantiate(k, ExprId(cn.c), k_mk_fvar(k, fid))
		}
		return ""
	case .Recursor:
		ty, err := infer_type(k, d.type)
		if err != "" { return fmt.tprintf("recursor %s type: %s", dname, err) }
		if _, serr := ensure_sort(k, ty); serr != "" {
			return fmt.tprintf("recursor %s type is not a sort: %s", dname, serr)
		}
		ind, iok := env_get_id(k.env, d.rec_ind_id)
		if !iok || ind.kind != .Inductive {
			return fmt.tprintf("recursor %s: unknown inductive %s", dname, env_name_str(k.env, d.rec_ind_id))
		}
		expected := d.num_params + d.num_motives + d.num_minors + d.num_indices + 1
		if _, serr := strip_binders(k, d.type, expected); serr != "" {
			return fmt.tprintf("recursor %s: %s", dname, serr)
		}
		for r in d.rules {
			cd, ok := env_get_id(k.env, r.ctor_id)
			if !ok || cd.kind != .Ctor || cd.ind_id != d.rec_ind_id {
				return fmt.tprintf("recursor %s: rule for unknown constructor %s", dname, env_name_str(k.env, r.ctor_id))
			}
			if r.nfields != cd.num_fields {
				return fmt.tprintf("recursor %s: rule %s field count %d != %d", dname, env_name_str(k.env, r.ctor_id), r.nfields, cd.num_fields)
			}
		}
		return check_recursor_rules(k, d, ind)
	case .Def, .Theorem:
		kind_str := d.kind == .Theorem ? "theorem" : "definition"
		ty, err := infer_type(k, d.type)
		if err != "" { return fmt.tprintf("%s %s type: %s", kind_str, dname, err) }
		ty_sort, serr := ensure_sort(k, ty)
		if serr != "" {
			return fmt.tprintf("%s %s type is not a sort: %s", kind_str, dname, serr)
		}
		if d.kind == .Theorem && ty_sort != LEVEL_ZERO {
			return fmt.tprintf("theorem %s type is not in Prop", dname)
		}
		if d.value == EXPR_NIL {
			if d.kind == .Theorem || d.order_idx >= 0 {
				return fmt.tprintf("%s %s has nil value", kind_str, dname)
			}
			return ""
		}
		val_ty, verr := infer_type(k, d.value)
		if verr != "" { return fmt.tprintf("%s %s value: %s", kind_str, dname, verr) }
		eq, derr := is_def_eq(k, val_ty, d.type)
		if derr != "" { return fmt.tprintf("%s %s defeq: %s", kind_str, dname, derr) }
		if !eq {
			return fmt.tprintf("%s %s: value type %s is not definitionally equal to declared type %s", kind_str, dname, expr_repr(k, val_ty), expr_repr(k, d.type))
		}
		return ""
	}
	return "unknown declaration kind"
}

Check_Worker :: struct {
	env:        ^Env,
	next:       ^u32,
	failed:     ^bool,
	err_msg:    string,
	profile_ms: int,
	cur_idx:    i32,
	cur_ns:     i64,
}

Profile_Watch :: struct {
	env:        ^Env,
	workers:    []Check_Worker,
	done:       ^bool,
	profile_ms: int,
}

profile_watch_proc :: proc(t: ^thread.Thread) {
	pw := (^Profile_Watch)(t.data)
	thresh := pw.profile_ms
	if thresh < 100 { thresh = 100 }
	for !sync.atomic_load(pw.done) {
		time.sleep(time.Duration(thresh) * time.Millisecond)
		if sync.atomic_load(pw.done) { return }
		now_ns := time.tick_now()._nsec
		for &w in pw.workers {
			idx := sync.atomic_load(&w.cur_idx)
			start_ns := sync.atomic_load(&w.cur_ns)
			if idx >= 0 && start_ns > 0 {
				ms := int((now_ns - start_ns) / 1_000_000)
				if ms >= thresh {
					fmt.eprintf("STALLED %dms %s\n", ms, env_name_str(pw.env, pw.env.order[idx].name_id))
				}
			}
		}
	}
}

check_worker_proc :: proc(t: ^thread.Thread) {
	w := (^Check_Worker)(t.data)
	check_worker_run(w)
}

check_worker_run :: proc(w: ^Check_Worker) {
	k := kernel_new(w.env)
	defer kernel_destroy(k)
	n := len(w.env.order)
	for {
		if sync.atomic_load(w.failed) { return }
		slot := int(sync.atomic_add(w.next, 1))
		if slot >= n { return }
		// Reverse order: heavy top-level theorems start immediately.
		ord_idx := n - 1 - slot
		d := w.env.order[ord_idx]
		t0: time.Tick
		if w.profile_ms >= 0 {
			t0 = time.tick_now()
			sync.atomic_store(&w.cur_ns, t0._nsec)
			sync.atomic_store(&w.cur_idx, i32(ord_idx))
		}
		cerr := check_decl(k, d)
		if w.profile_ms >= 0 {
			sync.atomic_store(&w.cur_idx, -1)
			ms := int(time.duration_milliseconds(time.tick_since(t0)))
			if ms >= w.profile_ms {
				fmt.eprintf("PROFILE %dms %s\n", ms, env_name_str(w.env, d.name_id))
			}
		}
		if cerr != "" {
			w.err_msg = fmt.aprintf("%s: %s", env_name_str(w.env, d.name_id), cerr)
			sync.atomic_store(w.failed, true)
			return
		}
	}
}

check_env :: proc(env: ^Env, jobs: int = 1, profile_ms: int = -1) -> (checked: int, theorems: int, axioms: [dynamic]string, err: string) {
	env_finalize(env)
	n := len(env.order)
	if n == 0 { return 0, 0, axioms, "" }

	j := jobs
	if j < 1 { j = 1 }
	if j > n { j = n }

	if j == 1 && profile_ms < 0 {
		k := kernel_new(env)
		defer kernel_destroy(k)
		for d in env.order {
			cerr := check_decl(k, d)
			if cerr != "" {
				return checked, theorems, axioms, fmt.tprintf("%s: %s", env_name_str(env, d.name_id), cerr)
			}
			checked += 1
			if d.kind == .Theorem { theorems += 1 }
		}
	} else {
		next: u32 = 0
		failed := false
		workers := make([]Check_Worker, j)
		defer delete(workers)
		for i in 0 ..< j {
			workers[i] = Check_Worker{env = env, next = &next, failed = &failed, profile_ms = profile_ms, cur_idx = -1}
		}
		watch_done := false
		var_pw := Profile_Watch{env = env, workers = workers, done = &watch_done, profile_ms = profile_ms}
		watch_t: ^thread.Thread = nil
		if profile_ms >= 0 {
			watch_t = thread.create(profile_watch_proc)
			watch_t.data = &var_pw
			thread.start(watch_t)
		}
		threads := make([]^thread.Thread, j - 1)
		defer delete(threads)
		for i in 0 ..< j - 1 {
			t := thread.create(check_worker_proc)
			t.data = &workers[i + 1]
			threads[i] = t
			thread.start(t)
		}
		check_worker_run(&workers[0])
		thread.join_multiple(..threads)
		for t in threads { thread.destroy(t) }
		if watch_t != nil {
			sync.atomic_store(&watch_done, true)
			thread.join(watch_t)
			thread.destroy(watch_t)
		}
		for w in workers {
			if w.err_msg != "" {
				return 0, 0, axioms, w.err_msg
			}
		}
		checked = n
		for d in env.order {
			if d.kind == .Theorem { theorems += 1 }
		}
	}

	seen_ax := make(map[NameId]bool)
	defer delete(seen_ax)
	for d in env.order {
		if d.kind == .Axiom && !seen_ax[d.name_id] {
			seen_ax[d.name_id] = true
			append(&axioms, env_name_str(env, d.name_id))
		}
	}
	slice.sort(axioms[:])
	return checked, theorems, axioms, ""
}

// ---------- Builtins ----------

mk_decl_id :: proc(kind: Decl_Kind, name_id: NameId, ty, val: ExprId, lvl_params: []NameId = nil) -> ^Decl {
	d := new(Decl)
	d.kind = kind
	d.name_id = name_id
	d.type = ty
	d.value = val
	d.order_idx = -1
	if lvl_params != nil {
		cp := make([]NameId, len(lvl_params))
		copy(cp, lvl_params)
		d.level_params = cp
	}
	return d
}

mk_decl :: proc(env: ^Env, kind: Decl_Kind, name: string, ty, val: ExprId, lvl_param_names: []string = nil) -> ^Decl {
	nid := env_intern_name(env, name)
	ups: []NameId
	if lvl_param_names != nil {
		ups = make([]NameId, len(lvl_param_names))
		for s, i in lvl_param_names { ups[i] = env_intern_name(env, s) }
	}
	return mk_decl_id(kind, nid, ty, val, ups)
}

make_name_ids :: proc(ids: []NameId) -> []NameId {
	out := make([]NameId, len(ids))
	copy(out, ids)
	return out
}

register_builtins :: proc(env: ^Env) {
	b := &env.ids
	u := base_level_param(env, b.u_param)
	u1 := base_level_param(env, b.u1_param)
	v := base_level_param(env, b.v_param)

	nat_c := base_mk_const(env, b.nat)
	nat_zero_c := base_mk_const(env, b.nat_zero)
	nat_succ_c := base_mk_const(env, b.nat_succ)
	bool_c := base_mk_const(env, b.bool_)
	false_c := base_mk_const(env, b.false_)

	// --- Nat ---
	nat_ind := mk_decl_id(.Inductive, b.nat, base_mk_sort(env, LEVEL_ONE), EXPR_NIL)
	nat_ind.ctor_ids = make_name_ids([]NameId{b.nat_zero, b.nat_succ})
	env_put_core_builtin(env, nat_ind)

	zd := mk_decl_id(.Ctor, b.nat_zero, nat_c, EXPR_NIL)
	zd.ind_id = b.nat; zd.num_fields = 0; zd.ctor_idx = 0
	env_put_core_builtin(env, zd)

	sd := mk_decl_id(.Ctor, b.nat_succ, base_mk_forall(env, env_intern_name(env, "n"), nat_c, nat_c), EXPR_NIL)
	sd.ind_id = b.nat; sd.num_fields = 1; sd.ctor_idx = 1
	env_put_core_builtin(env, sd)

	// Nat.rec
	{
		n_nm := env_intern_name(env, "n")
		motive_ty := base_mk_forall(env, n_nm, nat_c, base_mk_sort(env, u))
		zero_ty := base_mk_app(env, base_mk_bvar(env, 0), nat_zero_c)
		succ_ty := base_mk_forall(env, n_nm, nat_c,
			base_mk_forall(env, env_intern_name(env, "ih"), base_mk_app(env, base_mk_bvar(env, 2), base_mk_bvar(env, 0)),
				base_mk_app(env, base_mk_bvar(env, 3), base_mk_app(env, nat_succ_c, base_mk_bvar(env, 1)))))
		body := base_mk_app(env, base_mk_bvar(env, 3), base_mk_bvar(env, 0))
		rec_ty := base_mk_forall(env, env_intern_name(env, "motive"), motive_ty,
			base_mk_forall(env, env_intern_name(env, "zeroCase"), zero_ty,
				base_mk_forall(env, env_intern_name(env, "succCase"), succ_ty,
					base_mk_forall(env, n_nm, nat_c, body))))
		d := mk_decl_id(.Recursor, b.nat_rec, rec_ty, EXPR_NIL, []NameId{b.u_param})
		d.rec_ind_id = b.nat; d.num_motives = 1; d.num_minors = 2
		rec_app := base_app_spine(env, base_mk_const(env, b.nat_rec, []LevelId{u}), []ExprId{base_mk_bvar(env, 4), base_mk_bvar(env, 3), base_mk_bvar(env, 2), base_mk_bvar(env, 0)})
		succ_rhs := base_app_spine(env, base_mk_bvar(env, 2), []ExprId{base_mk_bvar(env, 0), rec_app})
		rules := make([]Rec_Rule, 2)
		rules[0] = Rec_Rule{ctor_id = b.nat_zero, nfields = 0, rhs = base_mk_bvar(env, 2)}
		rules[1] = Rec_Rule{ctor_id = b.nat_succ, nfields = 1, rhs = succ_rhs}
		d.rules = rules
		env_put_core_builtin(env, d)
	}
	// Nat ops (core builtins excluded in LeadinExportMain.isKernelBuiltin)
	{
		anm := env_intern_name(env, "a")
		bnm := env_intern_name(env, "b")
		nat_bin_ty := base_mk_forall(env, anm, nat_c, base_mk_forall(env, bnm, nat_c, nat_c))
		bool_bin_ty := base_mk_forall(env, anm, nat_c, base_mk_forall(env, bnm, nat_c, bool_c))
		eq_ty := base_app_spine(env, base_mk_const(env, b.eq, []LevelId{LEVEL_ONE}), []ExprId{nat_c, base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
		dec_ty := base_mk_forall(env, anm, nat_c, base_mk_forall(env, bnm, nat_c, base_mk_app(env, base_mk_const(env, b.decidable), eq_ty)))
		for nid in ([]NameId{b.nat_add, b.nat_mul, b.nat_sub, b.nat_mod, b.nat_pow, b.nat_shiftLeft, b.nat_shiftRight}) {
			env_put_core_builtin(env, mk_decl_id(.Def, nid, nat_bin_ty, EXPR_NIL))
		}
		env_put_builtin(env, mk_decl_id(.Def, b.nat_div, nat_bin_ty, EXPR_NIL))
		env_put_core_builtin(env, mk_decl_id(.Def, b.nat_beq, bool_bin_ty, EXPR_NIL))
		env_put_core_builtin(env, mk_decl_id(.Def, b.nat_ble, bool_bin_ty, EXPR_NIL))
		env_put_builtin(env, mk_decl_id(.Def, b.nat_decEq, dec_ty, EXPR_NIL))
	}
	// --- Bool ---
	{
		d := mk_decl_id(.Inductive, b.bool_, base_mk_sort(env, LEVEL_ONE), EXPR_NIL)
		d.ctor_ids = make_name_ids([]NameId{b.bool_true, b.bool_false})
		env_put_core_builtin(env, d)
		t := mk_decl_id(.Ctor, b.bool_true, bool_c, EXPR_NIL); t.ind_id = b.bool_; t.ctor_idx = 0
		f := mk_decl_id(.Ctor, b.bool_false, bool_c, EXPR_NIL); f.ind_id = b.bool_; f.ctor_idx = 1
		env_put_core_builtin(env, t); env_put_core_builtin(env, f)
	}
	// --- String ---
	{
		env_put_builtin(env, mk_decl_id(.Inductive, b.str, base_mk_sort(env, LEVEL_ONE), EXPR_NIL))
	}
	// --- Eq ---
	{
		alpha_nm := env_intern_name(env, "α")
		a_nm := env_intern_name(env, "a")
		b_nm := env_intern_name(env, "b")
		eq_ind_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u),
			base_mk_forall(env, a_nm, base_mk_bvar(env, 0),
				base_mk_forall(env, b_nm, base_mk_bvar(env, 1), base_mk_sort0(env))))
		d := mk_decl_id(.Inductive, b.eq, eq_ind_ty, EXPR_NIL, []NameId{b.u_param})
		d.num_params = 2; d.num_indices = 1; d.ctor_ids = make_name_ids([]NameId{b.eq_refl})
		env_put_core_builtin(env, d)

		refl_eq := base_app_spine(env, base_mk_const(env, b.eq, []LevelId{u}), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0), base_mk_bvar(env, 0)})
		refl_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u), base_mk_forall(env, a_nm, base_mk_bvar(env, 0), refl_eq))
		rd := mk_decl_id(.Ctor, b.eq_refl, refl_ty, EXPR_NIL, []NameId{b.u_param})
		rd.ind_id = b.eq; rd.num_fields = 0; rd.ctor_idx = 0
		env_put_core_builtin(env, rd)

		eq_ab := base_app_spine(env, base_mk_const(env, b.eq, []LevelId{u1}), []ExprId{base_mk_bvar(env, 2), base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
		motive_ty := base_mk_forall(env, b_nm, base_mk_bvar(env, 1), base_mk_forall(env, env_intern_name(env, "h"), eq_ab, base_mk_sort(env, u)))
		refl_app := base_app_spine(env, base_mk_const(env, b.eq_refl, []LevelId{u1}), []ExprId{base_mk_bvar(env, 2), base_mk_bvar(env, 1)})
		minor_ty := base_app_spine(env, base_mk_bvar(env, 0), []ExprId{base_mk_bvar(env, 1), refl_app})
		h_eq := base_app_spine(env, base_mk_const(env, b.eq, []LevelId{u1}), []ExprId{base_mk_bvar(env, 4), base_mk_bvar(env, 3), base_mk_bvar(env, 0)})
		body := base_app_spine(env, base_mk_bvar(env, 3), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
		rec_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u1),
			base_mk_forall(env, a_nm, base_mk_bvar(env, 0),
				base_mk_forall(env, env_intern_name(env, "motive"), motive_ty,
					base_mk_forall(env, env_intern_name(env, "minor"), minor_ty,
						base_mk_forall(env, b_nm, base_mk_bvar(env, 3),
							base_mk_forall(env, env_intern_name(env, "h"), h_eq, body))))))
		eqd := mk_decl_id(.Recursor, b.eq_rec, rec_ty, EXPR_NIL, []NameId{b.u_param, b.u1_param})
		eqd.rec_ind_id = b.eq; eqd.num_params = 2; eqd.num_motives = 1; eqd.num_minors = 1; eqd.num_indices = 1; eqd.k_flag = true
		rules := make([]Rec_Rule, 1)
		rules[0] = Rec_Rule{ctor_id = b.eq_refl, nfields = 0, rhs = base_mk_bvar(env, 2)}
		eqd.rules = rules
		env_put_core_builtin(env, eqd)
	}
	// --- False ---
	{
		env_put_core_builtin(env, mk_decl_id(.Inductive, b.false_, base_mk_sort0(env), EXPR_NIL))
		motive_ty := base_mk_forall(env, env_intern_name(env, "x"), false_c, base_mk_sort(env, u))
		rec_ty := base_mk_forall(env, env_intern_name(env, "motive"), motive_ty,
			base_mk_forall(env, env_intern_name(env, "h"), false_c, base_mk_app(env, base_mk_bvar(env, 1), base_mk_bvar(env, 0))))
		rd := mk_decl_id(.Recursor, b.false_rec, rec_ty, EXPR_NIL, []NameId{b.u_param})
		rd.rec_ind_id = b.false_; rd.num_motives = 1; rd.num_minors = 0
		env_put_core_builtin(env, rd)
		elim_ty := base_mk_forall(env, env_intern_name(env, "C"), base_mk_sort(env, u),
			base_mk_forall(env, env_intern_name(env, "h"), false_c, base_mk_bvar(env, 1)))
		env_put_core_builtin(env, mk_decl_id(.Def, b.false_elim, elim_ty, EXPR_NIL, []NameId{b.u_param}))
	}
	// --- And ---
	{
		a_nm := env_intern_name(env, "a")
		b_nm := env_intern_name(env, "b")
		ind_ty := base_mk_forall(env, a_nm, base_mk_sort0(env), base_mk_forall(env, b_nm, base_mk_sort0(env), base_mk_sort0(env)))
		d := mk_decl_id(.Inductive, b.and_, ind_ty, EXPR_NIL)
		d.num_params = 2; d.ctor_ids = make_name_ids([]NameId{b.and_intro}); d.is_structure = true
		env_put_core_builtin(env, d)

		and_res := base_app_spine(env, base_mk_const(env, b.and_), []ExprId{base_mk_bvar(env, 3), base_mk_bvar(env, 2)})
		intro_ty := base_mk_forall(env, a_nm, base_mk_sort0(env),
			base_mk_forall(env, b_nm, base_mk_sort0(env),
				base_mk_forall(env, env_intern_name(env, "ha"), base_mk_bvar(env, 1),
					base_mk_forall(env, env_intern_name(env, "hb"), base_mk_bvar(env, 1), and_res))))
		cd := mk_decl_id(.Ctor, b.and_intro, intro_ty, EXPR_NIL)
		cd.ind_id = b.and_; cd.num_fields = 2; cd.ctor_idx = 0
		env_put_core_builtin(env, cd)

		motive_ty := base_mk_forall(env, env_intern_name(env, "h"), base_app_spine(env, base_mk_const(env, b.and_), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)}), base_mk_sort(env, u))
		intro_app := base_app_spine(env, base_mk_const(env, b.and_intro), []ExprId{base_mk_bvar(env, 4), base_mk_bvar(env, 3), base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
		minor_ty := base_mk_forall(env, env_intern_name(env, "x"), base_mk_bvar(env, 2),
			base_mk_forall(env, env_intern_name(env, "y"), base_mk_bvar(env, 2), base_mk_app(env, base_mk_bvar(env, 2), intro_app)))
		major_ty := base_app_spine(env, base_mk_const(env, b.and_), []ExprId{base_mk_bvar(env, 3), base_mk_bvar(env, 2)})
		body := base_mk_app(env, base_mk_bvar(env, 2), base_mk_bvar(env, 0))
		rec_ty := base_mk_forall(env, a_nm, base_mk_sort0(env),
			base_mk_forall(env, b_nm, base_mk_sort0(env),
				base_mk_forall(env, env_intern_name(env, "motive"), motive_ty,
					base_mk_forall(env, env_intern_name(env, "minor"), minor_ty,
						base_mk_forall(env, env_intern_name(env, "h"), major_ty, body)))))
		eqd := mk_decl_id(.Recursor, b.and_rec, rec_ty, EXPR_NIL, []NameId{b.u_param})
		eqd.rec_ind_id = b.and_; eqd.num_params = 2; eqd.num_motives = 1; eqd.num_minors = 1
		rules := make([]Rec_Rule, 1)
		rules[0] = Rec_Rule{ctor_id = b.and_intro, nfields = 2, rhs = base_app_spine(env, base_mk_bvar(env, 3), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)})}
		eqd.rules = rules
		env_put_core_builtin(env, eqd)
	}
	// --- Bool.Reflects + Decidable ---
	{
		p_nm := env_intern_name(env, "p")
		refl_ty := base_mk_forall(env, env_intern_name(env, "b"), bool_c, base_mk_forall(env, p_nm, base_mk_sort0(env), base_mk_sort0(env)))
		env_put_builtin(env, mk_decl_id(.Def, b.bool_reflects, refl_ty, EXPR_NIL))

		ind_ty := base_mk_forall(env, p_nm, base_mk_sort0(env), base_mk_sort0(env))
		d := mk_decl_id(.Inductive, b.decidable, ind_ty, EXPR_NIL)
		d.num_params = 1; d.ctor_ids = make_name_ids([]NameId{b.decidable_intro})
		env_put_builtin(env, d)

		refl_app := base_app_spine(env, base_mk_const(env, b.bool_reflects), []ExprId{base_mk_bvar(env, 0), base_mk_bvar(env, 1)})
		dec_res := base_mk_app(env, base_mk_const(env, b.decidable), base_mk_bvar(env, 2))
		intro_ty := base_mk_forall(env, p_nm, base_mk_sort0(env),
			base_mk_forall(env, env_intern_name(env, "decide"), bool_c,
				base_mk_forall(env, env_intern_name(env, "reflects"), refl_app, dec_res)))
		cd := mk_decl_id(.Ctor, b.decidable_intro, intro_ty, EXPR_NIL)
		cd.ind_id = b.decidable; cd.num_fields = 2; cd.ctor_idx = 0
		env_put_builtin(env, cd)

		true_ty := base_mk_forall(env, p_nm, base_mk_sort0(env), base_mk_forall(env, env_intern_name(env, "h"), base_mk_bvar(env, 0), base_mk_app(env, base_mk_const(env, b.decidable), base_mk_bvar(env, 1))))
		env_put_builtin(env, mk_decl_id(.Def, b.decidable_isTrue, true_ty, EXPR_NIL))
		not_ty := base_mk_forall(env, env_intern_name(env, "x"), base_mk_bvar(env, 0), false_c)
		false_ty := base_mk_forall(env, p_nm, base_mk_sort0(env), base_mk_forall(env, env_intern_name(env, "h"), not_ty, base_mk_app(env, base_mk_const(env, b.decidable), base_mk_bvar(env, 1))))
		env_put_builtin(env, mk_decl_id(.Def, b.decidable_isFalse, false_ty, EXPR_NIL))
	}
	register_quot(env)
	_ = v
}

register_quot :: proc(env: ^Env) {
	b := &env.ids
	u := base_level_param(env, b.u_param)
	v := base_level_param(env, b.v_param)

	alpha_nm := env_intern_name(env, "α")
	r_nm := env_intern_name(env, "r")
	a_nm := env_intern_name(env, "a")
	b_nm := env_intern_name(env, "b")

	r_ty := base_mk_forall(env, a_nm, base_mk_bvar(env, 0), base_mk_forall(env, b_nm, base_mk_bvar(env, 1), base_mk_sort0(env)))
	ind_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u), base_mk_forall(env, r_nm, r_ty, base_mk_sort(env, u)))
	d := mk_decl_id(.Inductive, b.quot, ind_ty, EXPR_NIL, []NameId{b.u_param})
	d.num_params = 2; d.ctor_ids = make_name_ids([]NameId{b.quot_mk})
	env_put_core_builtin(env, d)

	mk_res := base_app_spine(env, base_mk_const(env, b.quot, []LevelId{u}), []ExprId{base_mk_bvar(env, 2), base_mk_bvar(env, 1)})
	mk_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u), base_mk_forall(env, r_nm, r_ty, base_mk_forall(env, a_nm, base_mk_bvar(env, 1), mk_res)))
	cd := mk_decl_id(.Ctor, b.quot_mk, mk_ty, EXPR_NIL, []NameId{b.u_param})
	cd.ind_id = b.quot; cd.num_fields = 1; cd.ctor_idx = 0
	env_put_core_builtin(env, cd)

	f_ty := base_mk_forall(env, env_intern_name(env, "x"), base_mk_bvar(env, 2), base_mk_bvar(env, 1))
	r_ab := base_app_spine(env, base_mk_bvar(env, 4), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
	fa := base_mk_app(env, base_mk_bvar(env, 3), base_mk_bvar(env, 2))
	fb := base_mk_app(env, base_mk_bvar(env, 3), base_mk_bvar(env, 1))
	eq_f := base_app_spine(env, base_mk_const(env, b.eq, []LevelId{v}), []ExprId{base_mk_bvar(env, 4), fa, fb})
	h_ty := base_mk_forall(env, a_nm, base_mk_bvar(env, 3), base_mk_forall(env, b_nm, base_mk_bvar(env, 4), base_mk_forall(env, env_intern_name(env, "hab"), r_ab, eq_f)))
	q_ty := base_app_spine(env, base_mk_const(env, b.quot, []LevelId{u}), []ExprId{base_mk_bvar(env, 4), base_mk_bvar(env, 3)})
	lift_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u),
		base_mk_forall(env, r_nm, r_ty,
			base_mk_forall(env, env_intern_name(env, "β"), base_mk_sort(env, v),
				base_mk_forall(env, env_intern_name(env, "f"), f_ty,
					base_mk_forall(env, env_intern_name(env, "h"), h_ty,
						base_mk_forall(env, env_intern_name(env, "q"), q_ty, base_mk_bvar(env, 3)))))))
	env_put_core_builtin(env, mk_decl_id(.Def, b.quot_lift, lift_ty, EXPR_NIL, []NameId{b.u_param, b.v_param}))

	motive_ty := base_mk_forall(env, env_intern_name(env, "x"), base_app_spine(env, base_mk_const(env, b.quot, []LevelId{u}), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)}), base_mk_sort0(env))
	mk_app_ind := base_app_spine(env, base_mk_const(env, b.quot_mk, []LevelId{u}), []ExprId{base_mk_bvar(env, 3), base_mk_bvar(env, 2), base_mk_bvar(env, 0)})
	h_ind_ty := base_mk_forall(env, a_nm, base_mk_bvar(env, 2), base_mk_app(env, base_mk_bvar(env, 1), mk_app_ind))
	q_ind_ty := base_app_spine(env, base_mk_const(env, b.quot, []LevelId{u}), []ExprId{base_mk_bvar(env, 3), base_mk_bvar(env, 2)})
	quot_ind_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u),
		base_mk_forall(env, r_nm, r_ty,
			base_mk_forall(env, env_intern_name(env, "motive"), motive_ty,
				base_mk_forall(env, env_intern_name(env, "h"), h_ind_ty,
					base_mk_forall(env, env_intern_name(env, "q"), q_ind_ty, base_mk_app(env, base_mk_bvar(env, 2), base_mk_bvar(env, 0)))))))
	env_put_core_builtin(env, mk_decl_id(.Def, b.quot_ind, quot_ind_ty, EXPR_NIL, []NameId{b.u_param}))

	q_app := base_app_spine(env, base_mk_const(env, b.quot, []LevelId{u}), []ExprId{base_mk_bvar(env, 4), base_mk_bvar(env, 3)})
	mka := base_app_spine(env, base_mk_const(env, b.quot_mk, []LevelId{u}), []ExprId{base_mk_bvar(env, 4), base_mk_bvar(env, 3), base_mk_bvar(env, 2)})
	mkb := base_app_spine(env, base_mk_const(env, b.quot_mk, []LevelId{u}), []ExprId{base_mk_bvar(env, 4), base_mk_bvar(env, 3), base_mk_bvar(env, 1)})
	eq_q := base_app_spine(env, base_mk_const(env, b.eq, []LevelId{u}), []ExprId{q_app, mka, mkb})
	r_ab2 := base_app_spine(env, base_mk_bvar(env, 2), []ExprId{base_mk_bvar(env, 1), base_mk_bvar(env, 0)})
	sound_ty := base_mk_forall(env, alpha_nm, base_mk_sort(env, u),
		base_mk_forall(env, r_nm, r_ty,
			base_mk_forall(env, a_nm, base_mk_bvar(env, 1),
				base_mk_forall(env, b_nm, base_mk_bvar(env, 2),
					base_mk_forall(env, env_intern_name(env, "h"), r_ab2, eq_q)))))
	env_put_builtin(env, mk_decl_id(.Def, b.quot_sound, sound_ty, EXPR_NIL, []NameId{b.u_param}))
}
