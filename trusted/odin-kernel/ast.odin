package main

// Compact u32-indexed hash-consed CIC data types and flat open-addressed
// tables for the independent dual-kernel checker.
//
// Two-tier arena model:
//   - Env holds the immutable base levels/exprs/strings/level-pools built at
//     parse / setup time.
//   - Each Kernel worker appends temporary reduced terms to its own scratch
//     tier without locking, probing Env's read-only hash tables first whenever
//     all child IDs belong to the base tier.

import "core:fmt"
import "core:slice"
import "core:strings"

NameId :: distinct u32
LevelId :: distinct u32
ExprId :: distinct u32

NAME_ANON :: NameId(0)
LEVEL_ZERO :: LevelId(0)
LEVEL_ONE :: LevelId(1)
EXPR_NIL :: ExprId(0)

Level_Kind :: enum u8 {
	Zero,
	Succ,
	Max,
	IMax,
	Param,
}

Level_Node :: struct {
	kind:      Level_Kind,
	has_param: bool,
	a:         u32, // Succ inner, Max/IMax lhs, Param NameId
	b:         u32, // Max/IMax rhs
}

Expr_Kind :: enum u8 {
	BVar,
	FVar,
	Sort,
	Const,
	App,
	Lam,
	ForallE,
	LetE,
	Proj,
	LitNat,
	LitStr,
}

Expr_Flag :: enum u8 {
	Has_FVar,
	Has_Univ_Param,
}

Expr_Flags :: bit_set[Expr_Flag; u8]

Expr_Node :: struct {
	kind:             Expr_Kind,
	flags:            Expr_Flags,
	binder_info:      u8,
	_pad:             u8,
	loose_bvar_range: u32,
	a:                u32,
	b:                u32,
	c:                u32,
	d:                u32,
}

// ---------- Flat Open-Addressed Hash Tables ----------

hash_u32 :: #force_inline proc(x: u32) -> u64 {
	z := u64(x) + 0x9e3779b97f4a7c15
	z = (z ~ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ~ (z >> 27)) * 0x94d049bb133111eb
	return z ~ (z >> 31)
}

hash_u64 :: #force_inline proc(x: u64) -> u64 {
	z := x + 0x9e3779b97f4a7c15
	z = (z ~ (z >> 30)) * 0xbf58476d1ce4e5b9
	z = (z ~ (z >> 27)) * 0x94d049bb133111eb
	return z ~ (z >> 31)
}

hash_mix :: #force_inline proc(a, b: u64) -> u64 {
	z := (a ~ (b + 0x9e3779b97f4a7c15 + (a << 6) + (a >> 2))) * 0xbf58476d1ce4e5b9
	return z ~ (z >> 31)
}

// Power-of-2 slot table storing 1-based IDs (0 = empty) paired with a 32-bit hash tag.
HT_U32_Slot :: struct {
	id:  u32,
	tag: u32,
}

Hash_Table_U32 :: struct {
	slots: []HT_U32_Slot,
	mask:  u32,
	count: u32,
}

ht_u32_init :: proc(ht: ^Hash_Table_U32, cap_pow2: u32 = 1024) {
	cap := cap_pow2
	if cap < 16 { cap = 16 }
	ht.slots = make([]HT_U32_Slot, int(cap))
	ht.mask = cap - 1
	ht.count = 0
}

ht_u32_clear :: proc(ht: ^Hash_Table_U32) {
	if len(ht.slots) > 0 {
		slice.zero(ht.slots)
	}
	ht.count = 0
}

// Flat u32 -> u32 map (key 0 reserved for empty).
Flat_U32_Entry :: struct {
	key: u32,
	val: u32,
}

Flat_U32_Map :: struct {
	entries: []Flat_U32_Entry,
	mask:    u32,
	count:   u32,
}

flat_u32_init :: proc(m: ^Flat_U32_Map, cap_pow2: u32 = 1024) {
	cap := cap_pow2
	if cap < 16 { cap = 16 }
	m.entries = make([]Flat_U32_Entry, int(cap))
	m.mask = cap - 1
	m.count = 0
}

flat_u32_clear :: proc(m: ^Flat_U32_Map) {
	if len(m.entries) > 0 {
		slice.zero(m.entries)
	}
	m.count = 0
}

flat_u32_grow :: proc(m: ^Flat_U32_Map) {
	old := m.entries
	new_cap := u32(len(old) * 2)
	if new_cap < 16 { new_cap = 16 }
	m.entries = make([]Flat_U32_Entry, int(new_cap))
	m.mask = new_cap - 1
	m.count = 0
	for e in old {
		if e.key != 0 {
			flat_u32_put(m, e.key, e.val)
		}
	}
	delete(old)
}

flat_u32_get :: #force_inline proc(m: ^Flat_U32_Map, key: u32) -> (u32, bool) {
	if key == 0 || len(m.entries) == 0 { return 0, false }
	idx := u32(hash_u32(key)) & m.mask
	for {
		e := m.entries[idx]
		if e.key == 0 { return 0, false }
		if e.key == key { return e.val, true }
		idx = (idx + 1) & m.mask
	}
}

flat_u32_put :: proc(m: ^Flat_U32_Map, key: u32, val: u32) {
	if key == 0 { return }
	if len(m.entries) == 0 { flat_u32_init(m, 1024) }
	if m.count * 10 >= u32(len(m.entries)) * 6 {
		flat_u32_grow(m)
	}
	idx := u32(hash_u32(key)) & m.mask
	for {
		e := &m.entries[idx]
		if e.key == 0 {
			e.key = key
			e.val = val
			m.count += 1
			return
		}
		if e.key == key {
			e.val = val
			return
		}
		idx = (idx + 1) & m.mask
	}
}

// Flat u64 -> u8 map (val == 0 empty, 1 = false, 2 = true).
Flat_U64_Entry :: struct {
	key: u64,
	val: u8,
}

Flat_U64_Map :: struct {
	entries: []Flat_U64_Entry,
	mask:    u32,
	count:   u32,
}

flat_u64_init :: proc(m: ^Flat_U64_Map, cap_pow2: u32 = 2048) {
	cap := cap_pow2
	if cap < 16 { cap = 16 }
	m.entries = make([]Flat_U64_Entry, int(cap))
	m.mask = cap - 1
	m.count = 0
}

flat_u64_clear :: proc(m: ^Flat_U64_Map) {
	if len(m.entries) > 0 {
		slice.zero(m.entries)
	}
	m.count = 0
}

flat_u64_grow :: proc(m: ^Flat_U64_Map) {
	old := m.entries
	new_cap := u32(len(old) * 2)
	if new_cap < 16 { new_cap = 16 }
	m.entries = make([]Flat_U64_Entry, int(new_cap))
	m.mask = new_cap - 1
	m.count = 0
	for e in old {
		if e.val != 0 {
			flat_u64_put_raw(m, e.key, e.val)
		}
	}
	delete(old)
}

flat_u64_get :: #force_inline proc(m: ^Flat_U64_Map, key: u64) -> (bool, bool) {
	if len(m.entries) == 0 { return false, false }
	idx := u32(hash_u64(key)) & m.mask
	for {
		e := m.entries[idx]
		if e.val == 0 { return false, false }
		if e.key == key { return e.val == 2, true }
		idx = (idx + 1) & m.mask
	}
}

flat_u64_put_raw :: proc(m: ^Flat_U64_Map, key: u64, raw: u8) {
	if len(m.entries) == 0 { flat_u64_init(m, 2048) }
	if m.count * 10 >= u32(len(m.entries)) * 6 {
		flat_u64_grow(m)
	}
	idx := u32(hash_u64(key)) & m.mask
	for {
		e := &m.entries[idx]
		if e.val == 0 {
			e.key = key
			e.val = raw
			m.count += 1
			return
		}
		if e.key == key {
			e.val = raw
			return
		}
		idx = (idx + 1) & m.mask
	}
}

flat_u64_put :: proc(m: ^Flat_U64_Map, key: u64, val: bool) {
	flat_u64_put_raw(m, key, val ? 2 : 1)
}

// Generation-stamped u64 -> ExprId map with O(1) clear for DAG substitution.
Gen_Subst_Entry :: struct {
	key: u64,
	val: ExprId,
	gen: u32,
}

Gen_Subst_Map :: struct {
	entries: []Gen_Subst_Entry,
	mask:    u32,
	count:   u32,
	gen:     u32,
}

gen_subst_init :: proc(m: ^Gen_Subst_Map, cap_pow2: u32 = 1024) {
	cap := cap_pow2
	if cap < 16 { cap = 16 }
	m.entries = make([]Gen_Subst_Entry, int(cap))
	m.mask = cap - 1
	m.count = 0
	m.gen = 1
}

gen_subst_clear :: proc(m: ^Gen_Subst_Map) {
	if len(m.entries) == 0 {
		gen_subst_init(m, 1024)
		return
	}
	m.gen += 1
	m.count = 0
	if m.gen == 0 {
		for i in 0 ..< len(m.entries) { m.entries[i].gen = 0 }
		m.gen = 1
	}
}

gen_subst_grow :: proc(m: ^Gen_Subst_Map) {
	old := m.entries
	cur_gen := m.gen
	new_cap := u32(len(old) * 2)
	if new_cap < 16 { new_cap = 16 }
	m.entries = make([]Gen_Subst_Entry, int(new_cap))
	m.mask = new_cap - 1
	m.count = 0
	m.gen = cur_gen
	for e in old {
		if e.gen == cur_gen {
			gen_subst_put(m, e.key, e.val)
		}
	}
	delete(old)
}

gen_subst_get :: #force_inline proc(m: ^Gen_Subst_Map, key: u64) -> (ExprId, bool) {
	if len(m.entries) == 0 { return EXPR_NIL, false }
	idx := u32(hash_u64(key)) & m.mask
	for {
		e := m.entries[idx]
		if e.gen != m.gen { return EXPR_NIL, false }
		if e.key == key { return e.val, true }
		idx = (idx + 1) & m.mask
	}
}

gen_subst_put :: proc(m: ^Gen_Subst_Map, key: u64, val: ExprId) {
	if len(m.entries) == 0 { gen_subst_init(m, 1024) }
	if m.count * 10 >= u32(len(m.entries)) * 6 {
		gen_subst_grow(m)
	}
	idx := u32(hash_u64(key)) & m.mask
	for {
		e := &m.entries[idx]
		if e.gen != m.gen {
			e.key = key
			e.val = val
			e.gen = m.gen
			m.count += 1
			return
		}
		if e.key == key {
			e.val = val
			return
		}
		idx = (idx + 1) & m.mask
	}
}

// ---------- Declarations & Environment ----------

Decl_Kind :: enum u8 {
	Axiom,
	Def,
	Theorem,
	Inductive,
	Ctor,
	Recursor,
}

Rec_Rule :: struct {
	ctor_id: NameId,
	nfields: u32,
	rhs:     ExprId,
}

BigNat_Slice :: struct {
	off: u32,
	len: u32,
}

Decl :: struct {
	kind:                   Decl_Kind,
	name_id:                NameId,
	type:                   ExprId,
	value:                  ExprId, // EXPR_NIL for axiom/inductive/ctor/recursor & specials
	level_params:           []NameId,
	hint_height:            u32,
	arity:                  u16,    // leading ForallE binder count in type
	order_idx:              i32,    // -1 for builtins, 0..N-1 for env.order declarations
	is_core_builtin:        bool,
	is_nonrec_single_ctor:  bool,
	// inductive
	num_params:             u32,
	num_indices:            u32,
	ctor_ids:               []NameId,
	is_structure:           bool,
	// ctor
	ind_id:                 NameId,
	ctor_idx:               u32,
	num_fields:             u32,
	// recursor
	rec_ind_id:             NameId,
	num_motives:            u32,
	num_minors:             u32,
	k_flag:                 bool,
	rules:                  []Rec_Rule,
}

Builtin_Ids :: struct {
	nat, nat_zero, nat_succ, nat_rec, nat_pred:                   NameId,
	nat_add, nat_mul, nat_sub, nat_div, nat_mod, nat_pow:         NameId,
	nat_beq, nat_ble, nat_decEq, nat_decLe, nat_modCore:          NameId,
	nat_land, nat_lor, nat_xor, nat_shiftLeft, nat_shiftRight:    NameId,
	bool_, bool_true, bool_false, bool_reflects:                  NameId,
	str, str_ofList, char_type, char_ofNat, list_nil, list_cons:  NameId,
	eq, eq_refl, eq_rec:                                          NameId,
	false_, false_rec, false_elim:                                NameId,
	and_, and_intro, and_rec:                                     NameId,
	decidable, decidable_intro, decidable_isTrue, decidable_isFalse: NameId,
	not_, le_le, instLENat, ite:                                  NameId,
	iff, nonempty:                                                NameId,
	quot, quot_mk, quot_lift, quot_ind, quot_sound:               NameId,
	propext, classical_choice:                                    NameId,
	u_param, u1_param, v_param:                                   NameId,
}

Env :: struct {
	names:             [dynamic]string,
	name_map:          map[string]NameId,
	ids:               Builtin_Ids,
	base_levels:       [dynamic]Level_Node,
	base_level_ht:     Hash_Table_U32,
	base_exprs:        [dynamic]Expr_Node,
	base_expr_ht:      Hash_Table_U32,
	base_lvl_pool:     [dynamic]LevelId,
	base_strs:         [dynamic]string,
	base_bignat_limbs: [dynamic]u64,
	base_bignats:      [dynamic]BigNat_Slice,
	decls_by_id:       [dynamic]^Decl,
	order:             [dynamic]^Decl,
	ver:               int,
}

env_intern_name :: proc(env: ^Env, name: string) -> NameId {
	if name == "" { return NAME_ANON }
	if id, ok := env.name_map[name]; ok { return id }
	id := NameId(len(env.names))
	owned := strings.clone(name)
	append(&env.names, owned)
	env.name_map[owned] = id
	for len(env.decls_by_id) < len(env.names) {
		append(&env.decls_by_id, nil)
	}
	return id
}

// Allocate NameId directly from parent NameId and part (no intermediate joined string allocation if possible,
// still interned into name_map for exact dedup with string names).
env_intern_name_child :: proc(env: ^Env, parent: NameId, part: string) -> NameId {
	if parent == NAME_ANON { return env_intern_name(env, part) }
	if part == "" { return parent }
	pname := env_name_str(env, parent)
	joined := fmt.tprintf("%s.%s", pname, part)
	return env_intern_name(env, joined)
}

env_name_str :: proc(env: ^Env, id: NameId) -> string {
	i := int(id)
	if i < 0 || i >= len(env.names) { return "" }
	return env.names[i]
}

env_find_name :: proc(env: ^Env, name: string) -> (NameId, bool) {
	if name == "" { return NAME_ANON, true }
	id, ok := env.name_map[name]
	return id, ok
}

env_get_id :: proc(env: ^Env, id: NameId) -> (^Decl, bool) {
	i := int(id)
	if i <= 0 || i >= len(env.decls_by_id) { return nil, false }
	d := env.decls_by_id[i]
	return d, d != nil
}

env_get :: proc(env: ^Env, name: string) -> (^Decl, bool) {
	id, ok := env_find_name(env, name)
	if !ok { return nil, false }
	return env_get_id(env, id)
}

env_put_builtin :: proc(env: ^Env, d: ^Decl) {
	idx := int(d.name_id)
	for len(env.decls_by_id) <= idx { append(&env.decls_by_id, nil) }
	d.order_idx = -1
	env.decls_by_id[idx] = d
	env.ver += 1
}

env_put_core_builtin :: proc(env: ^Env, d: ^Decl) {
	d.is_core_builtin = true
	env_put_builtin(env, d)
}

env_put_checked :: proc(env: ^Env, d: ^Decl) -> string {
	idx := int(d.name_id)
	for len(env.decls_by_id) <= idx { append(&env.decls_by_id, nil) }
	if existing := env.decls_by_id[idx]; existing != nil {
		if existing.is_core_builtin {
			return fmt.tprintf("cannot shadow core builtin declaration %s", env_name_str(env, d.name_id))
		}
		if existing.order_idx >= 0 {
			return fmt.tprintf("duplicate declaration %s", env_name_str(env, d.name_id))
		}
	}
	d.order_idx = i32(len(env.order))
	env.decls_by_id[idx] = d
	env.ver += 1
	append(&env.order, d)
	return ""
}

env_init :: proc(expr_ht_cap: u32 = 1024, expr_cap: int = 0) -> ^Env {
	e := new(Env)
	e.name_map = make(map[string]NameId)
	append(&e.names, "")
	append(&e.decls_by_id, nil)

	// Base levels: 0 = Zero, 1 = Succ(Zero)
	ht_u32_init(&e.base_level_ht, 256)
	append(&e.base_levels, Level_Node{kind = .Zero})
	append(&e.base_levels, Level_Node{kind = .Succ, a = 0})
	// Insert LEVEL_ONE into base_level_ht
	{
		h := level_hash_node(Level_Node{kind = .Succ, a = 0})
		idx := u32(h) & e.base_level_ht.mask
		e.base_level_ht.slots[idx] = HT_U32_Slot{id = u32(LEVEL_ONE) + 1, tag = u32(h >> 32)}
		e.base_level_ht.count = 1
	}

	// Base exprs: 0 = EXPR_NIL
	ht_u32_init(&e.base_expr_ht, expr_ht_cap)
	if expr_cap > 0 { reserve(&e.base_exprs, expr_cap + 1) }
	append(&e.base_exprs, Expr_Node{})

	// Pre-intern all builtin names.
	b := &e.ids
	b.nat = env_intern_name(e, "Nat")
	b.nat_zero = env_intern_name(e, "Nat.zero")
	b.nat_succ = env_intern_name(e, "Nat.succ")
	b.nat_rec = env_intern_name(e, "Nat.rec")
	b.nat_pred = env_intern_name(e, "Nat.pred")
	b.nat_add = env_intern_name(e, "Nat.add")
	b.nat_mul = env_intern_name(e, "Nat.mul")
	b.nat_sub = env_intern_name(e, "Nat.sub")
	b.nat_div = env_intern_name(e, "Nat.div")
	b.nat_mod = env_intern_name(e, "Nat.mod")
	b.nat_pow = env_intern_name(e, "Nat.pow")
	b.nat_beq = env_intern_name(e, "Nat.beq")
	b.nat_ble = env_intern_name(e, "Nat.ble")
	b.nat_decEq = env_intern_name(e, "Nat.decEq")
	b.nat_decLe = env_intern_name(e, "Nat.decLe")
	b.nat_modCore = env_intern_name(e, "Nat.modCore")
	b.nat_land = env_intern_name(e, "Nat.land")
	b.nat_lor = env_intern_name(e, "Nat.lor")
	b.nat_xor = env_intern_name(e, "Nat.xor")
	b.nat_shiftLeft = env_intern_name(e, "Nat.shiftLeft")
	b.nat_shiftRight = env_intern_name(e, "Nat.shiftRight")
	b.bool_ = env_intern_name(e, "Bool")
	b.bool_true = env_intern_name(e, "Bool.true")
	b.bool_false = env_intern_name(e, "Bool.false")
	b.bool_reflects = env_intern_name(e, "Bool.Reflects")
	b.str = env_intern_name(e, "String")
	b.str_ofList = env_intern_name(e, "String.ofList")
	b.char_type = env_intern_name(e, "Char")
	b.char_ofNat = env_intern_name(e, "Char.ofNat")
	b.list_nil = env_intern_name(e, "List.nil")
	b.list_cons = env_intern_name(e, "List.cons")
	b.eq = env_intern_name(e, "Eq")
	b.eq_refl = env_intern_name(e, "Eq.refl")
	b.eq_rec = env_intern_name(e, "Eq.rec")
	b.false_ = env_intern_name(e, "False")
	b.false_rec = env_intern_name(e, "False.rec")
	b.false_elim = env_intern_name(e, "False.elim")
	b.and_ = env_intern_name(e, "And")
	b.and_intro = env_intern_name(e, "And.intro")
	b.and_rec = env_intern_name(e, "And.rec")
	b.decidable = env_intern_name(e, "Decidable")
	b.decidable_intro = env_intern_name(e, "Decidable.intro")
	b.decidable_isTrue = env_intern_name(e, "Decidable.isTrue")
	b.decidable_isFalse = env_intern_name(e, "Decidable.isFalse")
	b.not_ = env_intern_name(e, "Not")
	b.le_le = env_intern_name(e, "LE.le")
	b.instLENat = env_intern_name(e, "instLENat")
	b.ite = env_intern_name(e, "ite")
	b.iff = env_intern_name(e, "Iff")
	b.nonempty = env_intern_name(e, "Nonempty")
	b.quot = env_intern_name(e, "Quot")
	b.quot_mk = env_intern_name(e, "Quot.mk")
	b.quot_lift = env_intern_name(e, "Quot.lift")
	b.quot_ind = env_intern_name(e, "Quot.ind")
	b.quot_sound = env_intern_name(e, "Quot.sound")
	b.propext = env_intern_name(e, "propext")
	b.classical_choice = env_intern_name(e, "Classical.choice")
	b.u_param = env_intern_name(e, "u")
	b.u1_param = env_intern_name(e, "u_1")
	b.v_param = env_intern_name(e, "v")
	return e
}

// ---------- Base Level Interning & Equivalence (used by Env setup/parser) ----------

base_level_get :: proc(env: ^Env, id: LevelId) -> Level_Node {
	i := int(id)
	if i < 0 || i >= len(env.base_levels) { return Level_Node{kind = .Zero} }
	return env.base_levels[i]
}

level_hash_node :: #force_inline proc(n: Level_Node) -> u64 {
	return hash_mix(hash_mix(u64(n.kind), u64(n.a)), u64(n.b))
}

base_level_grow_ht :: proc(env: ^Env) {
	old := env.base_level_ht.slots
	new_cap := u32(len(old) * 2)
	if new_cap < 256 { new_cap = 256 }
	env.base_level_ht.slots = make([]HT_U32_Slot, int(new_cap))
	env.base_level_ht.mask = new_cap - 1
	env.base_level_ht.count = 0
	for slot in old {
		if slot.id != 0 {
			id := LevelId(slot.id - 1)
			n := env.base_levels[id]
			h := level_hash_node(n)
			idx := u32(h) & env.base_level_ht.mask
			for env.base_level_ht.slots[idx].id != 0 { idx = (idx + 1) & env.base_level_ht.mask }
			env.base_level_ht.slots[idx] = slot
			env.base_level_ht.count += 1
		}
	}
	delete(old)
}

base_level_intern_raw :: proc(env: ^Env, n: Level_Node) -> LevelId {
	if n.kind == .Zero { return LEVEL_ZERO }
	if n.kind == .Succ && n.a == 0 { return LEVEL_ONE }
	if env.base_level_ht.count * 10 >= u32(len(env.base_level_ht.slots)) * 6 {
		base_level_grow_ht(env)
	}
	h := level_hash_node(n)
	tag := u32(h >> 32)
	idx := u32(h) & env.base_level_ht.mask
	for {
		slot := env.base_level_ht.slots[idx]
		if slot.id == 0 {
			id := LevelId(len(env.base_levels))
			append(&env.base_levels, n)
			env.base_level_ht.slots[idx] = HT_U32_Slot{id = u32(id) + 1, tag = tag}
			env.base_level_ht.count += 1
			return id
		}
		if slot.tag == tag {
			cand := env.base_levels[slot.id - 1]
			if cand.kind == n.kind && cand.a == n.a && cand.b == n.b {
				return LevelId(slot.id - 1)
			}
		}
		idx = (idx + 1) & env.base_level_ht.mask
	}
}

base_level_param :: proc(env: ^Env, name_id: NameId) -> LevelId {
	if name_id == NAME_ANON { return LEVEL_ZERO }
	return base_level_intern_raw(env, Level_Node{kind = .Param, has_param = true, a = u32(name_id)})
}

base_level_succ :: proc(env: ^Env, a: LevelId) -> LevelId {
	na := base_level_get(env, a)
	return base_level_intern_raw(env, Level_Node{kind = .Succ, has_param = na.has_param, a = u32(a)})
}

base_flatten_max :: proc(env: ^Env, l: LevelId, buf: ^[64]LevelId, count: ^int) {
	n := base_level_get(env, l)
	if n.kind == .Max {
		base_flatten_max(env, LevelId(n.a), buf, count)
		base_flatten_max(env, LevelId(n.b), buf, count)
	} else if count^ < len(buf) {
		buf[count^] = l
		count^ += 1
	}
}

base_level_numeric_depth :: proc(env: ^Env, l: LevelId) -> (u32, bool) {
	cur := l
	k: u32 = 0
	for {
		n := base_level_get(env, cur)
		if n.kind == .Zero { return k, true }
		if n.kind != .Succ { return 0, false }
		k += 1
		cur = LevelId(n.a)
	}
}

base_level_max :: proc(env: ^Env, a, b_: LevelId) -> LevelId {
	if a == LEVEL_ZERO { return b_ }
	if b_ == LEVEL_ZERO { return a }
	if a == b_ { return a }
	buf: [64]LevelId
	cnt := 0
	base_flatten_max(env, a, &buf, &cnt)
	base_flatten_max(env, b_, &buf, &cnt)

	kept: [64]LevelId
	kcnt := 0
	max_num_k: u32 = 0
	max_num_id := LEVEL_ZERO
	for i in 0 ..< cnt {
		p := buf[i]
		if p == LEVEL_ZERO { continue }
		if nk, is_num := base_level_numeric_depth(env, p); is_num {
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
	// Insertion sort by u32(LevelId) for canonical order.
	for i in 1 ..< kcnt {
		j := i
		for j > 0 && u32(kept[j - 1]) > u32(kept[j]) {
			kept[j - 1], kept[j] = kept[j], kept[j - 1]
			j -= 1
		}
	}
	acc := kept[0]
	for i in 1 ..< kcnt {
		na := base_level_get(env, acc)
		nb := base_level_get(env, kept[i])
		acc = base_level_intern_raw(env, Level_Node{kind = .Max, has_param = na.has_param || nb.has_param, a = u32(acc), b = u32(kept[i])})
	}
	return acc
}

base_level_imax :: proc(env: ^Env, a, b_: LevelId) -> LevelId {
	if b_ == LEVEL_ZERO { return LEVEL_ZERO }
	if a == LEVEL_ZERO || a == LEVEL_ONE { return b_ }
	if a == b_ { return a }
	nb := base_level_get(env, b_)
	if nb.kind == .Succ { return base_level_max(env, a, b_) }
	na := base_level_get(env, a)
	return base_level_intern_raw(env, Level_Node{kind = .IMax, has_param = na.has_param || nb.has_param, a = u32(a), b = u32(b_)})
}

// ---------- Base Expr Interning ----------

base_expr_get :: proc(env: ^Env, id: ExprId) -> Expr_Node {
	i := int(id)
	if i <= 0 || i >= len(env.base_exprs) { return Expr_Node{} }
	return env.base_exprs[i]
}

base_const_lvls :: proc(env: ^Env, n: Expr_Node) -> []LevelId {
	if n.c == 0 { return nil }
	return env.base_lvl_pool[int(n.b) : int(n.b + n.c)]
}

base_bignat_limbs_of :: proc(env: ^Env, n: Expr_Node) -> []u64 {
	if n.c == 0 || int(n.a) >= len(env.base_bignats) { return nil }
	sl := env.base_bignats[n.a]
	return env.base_bignat_limbs[int(sl.off) : int(sl.off + sl.len)]
}

expr_node_hash :: #force_inline proc(n: Expr_Node, lvls: []LevelId, limbs: []u64 = nil) -> u64 {
	h := hash_u32(u32(n.kind))
	switch n.kind {
	case .BVar, .FVar, .Sort, .LitStr:
		h = hash_mix(h, u64(n.a))
	case .App:
		h = hash_mix(hash_mix(h, u64(n.a)), u64(n.b))
	case .LitNat:
		if n.c == 0 {
			h = hash_mix(hash_mix(h, u64(n.a)), u64(n.b))
		} else {
			h = hash_mix(h, 0xB16A7)
			for lm in limbs { h = hash_mix(h, lm) }
		}
	case .Lam, .ForallE:
		// Canonical alpha/binder-info-agnostic hash: only (dom, body)
		h = hash_mix(hash_mix(h, u64(n.b)), u64(n.c))
	case .LetE:
		// Ignore binder name_id (a): hash (ty, val, body)
		h = hash_mix(hash_mix(hash_mix(h, u64(n.b)), u64(n.c)), u64(n.d))
	case .Proj:
		h = hash_mix(hash_mix(hash_mix(h, u64(n.a)), u64(n.b)), u64(n.c))
	case .Const:
		h = hash_mix(h, u64(n.a))
		for lv in lvls { h = hash_mix(h, u64(lv)) }
	}
	return h
}

expr_node_match :: #force_inline proc(cand: Expr_Node, cand_lvls: []LevelId, cand_limbs: []u64, n: Expr_Node, lvls: []LevelId, limbs: []u64) -> bool {
	if cand.kind != n.kind { return false }
	switch n.kind {
	case .BVar, .FVar, .Sort, .LitStr:
		return cand.a == n.a
	case .App:
		return cand.a == n.a && cand.b == n.b
	case .LitNat:
		if cand.c != n.c { return false }
		if n.c == 0 { return cand.a == n.a && cand.b == n.b }
		if len(cand_limbs) != len(limbs) { return false }
		for i in 0 ..< len(limbs) {
			if cand_limbs[i] != limbs[i] { return false }
		}
		return true
	case .Lam, .ForallE:
		return cand.b == n.b && cand.c == n.c
	case .LetE:
		return cand.b == n.b && cand.c == n.c && cand.d == n.d
	case .Proj:
		return cand.a == n.a && cand.b == n.b && cand.c == n.c
	case .Const:
		if cand.a != n.a || len(cand_lvls) != len(lvls) { return false }
		for i in 0 ..< len(lvls) {
			if cand_lvls[i] != lvls[i] { return false }
		}
		return true
	}
	return false
}

base_expr_grow_ht :: proc(env: ^Env) {
	old := env.base_expr_ht.slots
	new_cap := u32(len(old) * 2)
	if new_cap < 1024 { new_cap = 1024 }
	env.base_expr_ht.slots = make([]HT_U32_Slot, int(new_cap))
	env.base_expr_ht.mask = new_cap - 1
	env.base_expr_ht.count = 0
	for slot in old {
		if slot.id != 0 {
			n := env.base_exprs[slot.id]
			lvls := n.kind == .Const ? base_const_lvls(env, n) : nil
			limbs := (n.kind == .LitNat && n.c != 0) ? base_bignat_limbs_of(env, n) : nil
			h := expr_node_hash(n, lvls, limbs)
			idx := u32(h) & env.base_expr_ht.mask
			for env.base_expr_ht.slots[idx].id != 0 { idx = (idx + 1) & env.base_expr_ht.mask }
			env.base_expr_ht.slots[idx] = slot
			env.base_expr_ht.count += 1
		}
	}
	delete(old)
}

base_expr_intern :: proc(env: ^Env, n_in: Expr_Node, lvls: []LevelId = nil, limbs: []u64 = nil) -> ExprId {
	if env.base_expr_ht.count * 10 >= u32(len(env.base_expr_ht.slots)) * 6 {
		base_expr_grow_ht(env)
	}
	n := n_in
	h := expr_node_hash(n, lvls, limbs)
	tag := u32(h >> 32)
	idx := u32(h) & env.base_expr_ht.mask
	for {
		slot := env.base_expr_ht.slots[idx]
		if slot.id == 0 {
			if n.kind == .Const && len(lvls) > 0 {
				n.b = u32(len(env.base_lvl_pool))
				n.c = u32(len(lvls))
				for lv in lvls { append(&env.base_lvl_pool, lv) }
			} else if n.kind == .LitNat && n.c != 0 {
				bidx := u32(len(env.base_bignats))
				off := u32(len(env.base_bignat_limbs))
				for lm in limbs { append(&env.base_bignat_limbs, lm) }
				append(&env.base_bignats, BigNat_Slice{off = off, len = u32(len(limbs))})
				n.a = bidx
			}
			id := ExprId(len(env.base_exprs))
			append(&env.base_exprs, n)
			env.base_expr_ht.slots[idx] = HT_U32_Slot{id = u32(id), tag = tag}
			env.base_expr_ht.count += 1
			return id
		}
		if slot.tag == tag {
			cand := env.base_exprs[slot.id]
			if cand.kind == n.kind {
				cand_lvls := cand.kind == .Const ? base_const_lvls(env, cand) : nil
				cand_limbs := (cand.kind == .LitNat && cand.c != 0) ? base_bignat_limbs_of(env, cand) : nil
				if expr_node_match(cand, cand_lvls, cand_limbs, n, lvls, limbs) {
					return ExprId(slot.id)
				}
			}
		}
		idx = (idx + 1) & env.base_expr_ht.mask
	}
}

base_mk_bvar :: proc(env: ^Env, bidx: u32) -> ExprId {
	return base_expr_intern(env, Expr_Node{kind = .BVar, loose_bvar_range = bidx + 1, a = bidx})
}

base_mk_sort :: proc(env: ^Env, l: LevelId) -> ExprId {
	ln := base_level_get(env, l)
	fl: Expr_Flags = ln.has_param ? {.Has_Univ_Param} : {}
	return base_expr_intern(env, Expr_Node{kind = .Sort, flags = fl, a = u32(l)})
}

base_mk_sort0 :: proc(env: ^Env) -> ExprId { return base_mk_sort(env, LEVEL_ZERO) }

base_mk_const :: proc(env: ^Env, name_id: NameId, lvls: []LevelId = nil) -> ExprId {
	fl: Expr_Flags
	for lv in lvls {
		if base_level_get(env, lv).has_param { fl += {.Has_Univ_Param} }
	}
	return base_expr_intern(env, Expr_Node{kind = .Const, flags = fl, a = u32(name_id)}, lvls)
}

base_mk_const_name :: proc(env: ^Env, name: string, lvls: []LevelId = nil) -> ExprId {
	return base_mk_const(env, env_intern_name(env, name), lvls)
}

base_mk_app :: proc(env: ^Env, fn, arg: ExprId) -> ExprId {
	nf := base_expr_get(env, fn)
	na := base_expr_get(env, arg)
	lbr := nf.loose_bvar_range > na.loose_bvar_range ? nf.loose_bvar_range : na.loose_bvar_range
	return base_expr_intern(env, Expr_Node{kind = .App, flags = nf.flags | na.flags, loose_bvar_range = lbr, a = u32(fn), b = u32(arg)})
}

base_mk_lam :: proc(env: ^Env, name_id: NameId, dom, body: ExprId, info: u8 = 0) -> ExprId {
	nd := base_expr_get(env, dom)
	nb := base_expr_get(env, body)
	bl := nb.loose_bvar_range > 0 ? nb.loose_bvar_range - 1 : 0
	lbr := nd.loose_bvar_range > bl ? nd.loose_bvar_range : bl
	return base_expr_intern(env, Expr_Node{kind = .Lam, flags = nd.flags | nb.flags, binder_info = info, loose_bvar_range = lbr, a = u32(name_id), b = u32(dom), c = u32(body)})
}

base_mk_forall :: proc(env: ^Env, name_id: NameId, dom, body: ExprId, info: u8 = 0) -> ExprId {
	nd := base_expr_get(env, dom)
	nb := base_expr_get(env, body)
	bl := nb.loose_bvar_range > 0 ? nb.loose_bvar_range - 1 : 0
	lbr := nd.loose_bvar_range > bl ? nd.loose_bvar_range : bl
	return base_expr_intern(env, Expr_Node{kind = .ForallE, flags = nd.flags | nb.flags, binder_info = info, loose_bvar_range = lbr, a = u32(name_id), b = u32(dom), c = u32(body)})
}

base_mk_let :: proc(env: ^Env, name_id: NameId, ty, val, body: ExprId) -> ExprId {
	nt := base_expr_get(env, ty)
	nv := base_expr_get(env, val)
	nb := base_expr_get(env, body)
	bl := nb.loose_bvar_range > 0 ? nb.loose_bvar_range - 1 : 0
	lbr := nt.loose_bvar_range > nv.loose_bvar_range ? nt.loose_bvar_range : nv.loose_bvar_range
	if bl > lbr { lbr = bl }
	return base_expr_intern(env, Expr_Node{kind = .LetE, flags = nt.flags | nv.flags | nb.flags, loose_bvar_range = lbr, a = u32(name_id), b = u32(ty), c = u32(val), d = u32(body)})
}

base_mk_proj :: proc(env: ^Env, struct_id: NameId, idx: u32, s: ExprId) -> ExprId {
	ns := base_expr_get(env, s)
	return base_expr_intern(env, Expr_Node{kind = .Proj, flags = ns.flags, loose_bvar_range = ns.loose_bvar_range, a = u32(struct_id), b = idx, c = u32(s)})
}

base_mk_litnat :: proc(env: ^Env, v: u64) -> ExprId {
	return base_expr_intern(env, Expr_Node{kind = .LitNat, a = u32(v & 0xFFFF_FFFF), b = u32(v >> 32)})
}

base_mk_litnat_limbs :: proc(env: ^Env, limbs: []u64) -> ExprId {
	n := len(limbs)
	for n > 0 && limbs[n - 1] == 0 { n -= 1 }
	if n == 0 { return base_mk_litnat(env, 0) }
	if n == 1 { return base_mk_litnat(env, limbs[0]) }
	return base_expr_intern(env, Expr_Node{kind = .LitNat, c = 1}, nil, limbs[:n])
}

base_mk_litstr :: proc(env: ^Env, s: string) -> ExprId {
	sidx := u32(len(env.base_strs))
	append(&env.base_strs, strings.clone(s))
	return base_expr_intern(env, Expr_Node{kind = .LitStr, a = sidx})
}

base_app_spine :: proc(env: ^Env, head: ExprId, args: []ExprId) -> ExprId {
	out := head
	for a in args { out = base_mk_app(env, out, a) }
	return out
}

// Precompute decl arities and non-recursive single-constructor flags after all decls are registered.
env_finalize :: proc(env: ^Env) {
	for d in env.decls_by_id {
		if d == nil { continue }
		n: u16 = 0
		cur := d.type
		for cur != EXPR_NIL {
			node := base_expr_get(env, cur)
			if node.kind != .ForallE { break }
			n += 1
			cur = ExprId(node.c)
		}
		d.arity = n
		if d.kind == .Inductive && len(d.ctor_ids) == 1 {
			if d.is_structure {
				d.is_nonrec_single_ctor = true
			} else if d.num_indices == 0 {
				cd, cok := env_get_id(env, d.ctor_ids[0])
				if cok && cd.kind == .Ctor {
					d.is_nonrec_single_ctor = !base_ctor_field_types_contain(env, cd, d, d.name_id)
				}
			}
		}
	}
}

base_expr_contains_const :: proc(env: ^Env, e: ExprId, target: NameId) -> bool {
	if e == EXPR_NIL { return false }
	n := base_expr_get(env, e)
	switch n.kind {
	case .Const:
		return NameId(n.a) == target
	case .App:
		return base_expr_contains_const(env, ExprId(n.a), target) || base_expr_contains_const(env, ExprId(n.b), target)
	case .Lam, .ForallE:
		return base_expr_contains_const(env, ExprId(n.b), target) || base_expr_contains_const(env, ExprId(n.c), target)
	case .LetE:
		return base_expr_contains_const(env, ExprId(n.b), target) || base_expr_contains_const(env, ExprId(n.c), target) || base_expr_contains_const(env, ExprId(n.d), target)
	case .Proj:
		return base_expr_contains_const(env, ExprId(n.c), target)
	case .BVar, .FVar, .Sort, .LitNat, .LitStr:
		return false
	}
	return false
}

base_ctor_field_types_contain :: proc(env: ^Env, ctor: ^Decl, ind: ^Decl, target: NameId) -> bool {
	cur := ctor.type
	total := ind.num_params + ctor.num_fields
	for _ in 0 ..< total {
		if cur == EXPR_NIL { return true }
		n := base_expr_get(env, cur)
		if n.kind != .ForallE { return true }
		if base_expr_contains_const(env, ExprId(n.b), target) { return true }
		cur = ExprId(n.c)
	}
	return false
}

// ---------- O(1) Local Context ----------

Local_Ctx :: struct {
	ty:      [dynamic]ExprId,
	val:     [dynamic]ExprId, // EXPR_NIL if not let-bound
	active:  [dynamic]bool,
	stack:   [dynamic]u32,
	next_id: u32,
}

local_ctx_init :: proc() -> Local_Ctx {
	c: Local_Ctx
	c.next_id = 1
	append(&c.ty, EXPR_NIL)
	append(&c.val, EXPR_NIL)
	append(&c.active, false)
	return c
}

local_ctx_reset :: proc(ctx: ^Local_Ctx) {
	clear(&ctx.stack)
	clear(&ctx.ty)
	clear(&ctx.val)
	clear(&ctx.active)
	append(&ctx.ty, EXPR_NIL)
	append(&ctx.val, EXPR_NIL)
	append(&ctx.active, false)
	ctx.next_id = 1
}

local_push :: proc(ctx: ^Local_Ctx, ty, val: ExprId) -> u32 {
	id := ctx.next_id
	ctx.next_id += 1
	for u32(len(ctx.ty)) <= id {
		append(&ctx.ty, EXPR_NIL)
		append(&ctx.val, EXPR_NIL)
		append(&ctx.active, false)
	}
	ctx.ty[id] = ty
	ctx.val[id] = val
	ctx.active[id] = true
	append(&ctx.stack, id)
	return id
}

local_pop_to :: proc(ctx: ^Local_Ctx, saved: int) {
	for len(ctx.stack) > saved {
		id := pop(&ctx.stack)
		ctx.active[id] = false
	}
}

local_lookup :: proc(ctx: ^Local_Ctx, id: u32) -> (ty: ExprId, val: ExprId, ok: bool) {
	if int(id) >= len(ctx.active) || !ctx.active[id] { return EXPR_NIL, EXPR_NIL, false }
	return ctx.ty[id], ctx.val[id], true
}
