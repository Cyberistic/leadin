package neg_guards

import "base:intrinsics"
import "core:encoding/endian"
import "core:fmt"
import "core:slice"
import "core:strings"

// Shared small helpers
PlainPair :: struct {
	x: i64,
	y: i64,
}

mut_bump :: proc(p: ^i64) {
	p^ += 1
}

mut_check :: proc(p: ^i64) -> bool {
	p^ += 1
	return p^ > 0
}

mut_u64 :: proc(p: ^u64) -> u64 {
	p^ += 1
	return p^
}

read_slice_len :: proc(s: []u8) -> int {
	return len(s)
}

pure_str :: proc(x: i64) -> string {
	if x > 0 {
		return "pos"
	}
	return "neg"
}

// 1. resolve_ro_struct: out-of-order and mismatched named fields (--profile=sep-heap)
RoPair :: struct {
	a: [2]u64,
	b: [2]u64,
}

@(rodata)
RO_OOR := RoPair{
	b = {1, 2},
	a = {3, 4},
}

@(rodata)
RO_MISMATCH := RoPair{
	c = {1, 2},
	b = {3, 4},
}

ro_read_pair :: proc(p: ^RoPair) -> u64 {
	return p.a[0]
}

bad_ro_struct_out_of_order :: proc() -> u64 {
	return ro_read_pair(&RO_OOR)
}

bad_ro_struct_mismatched_field :: proc() -> u64 {
	return ro_read_pair(&RO_MISMATCH)
}

// 2. Non-top-level defer (inside if / for)
bad_defer_in_if :: proc(flag: bool) -> i64 {
	acc: i64 = 0
	if flag {
		defer mut_bump(&acc)
	}
	return acc
}

bad_defer_in_for :: proc(n: i64) -> i64 {
	acc: i64 = 0
	for i: i64 = 0; i < n; i += 1 {
		defer mut_bump(&acc)
	}
	return acc
}

// 3. Short-circuit && / || with mutating RHS
bad_short_circuit_and :: proc(x: i64) -> i64 {
	acc: i64 = 0
	if x > 0 && mut_check(&acc) {
		return acc
	}
	return 0
}

bad_short_circuit_or :: proc(x: i64) -> i64 {
	acc: i64 = 0
	if x > 0 || mut_check(&acc) {
		return acc
	}
	return 0
}

// 4. endian.unchecked_put_u32le narrow / wide sub-slice
bad_put_u32le_narrow :: proc(dst: []u8, v: u32) {
	endian.unchecked_put_u32le(dst[0:2], v)
}

bad_put_u32le_wide :: proc(dst: []u8, v: u32) {
	endian.unchecked_put_u32le(dst[0:8], v)
}

// 5. mut_slice_off_var re-sliced dst passed to len(dst), dst[i], copy(dst, ...), or callee
bad_reslice_len :: proc(dst: []u8, v: u32) -> int {
	endian.unchecked_put_u32le(dst[0:4], v)
	dst = dst[4:]
	n := len(dst)
	return n
}

bad_reslice_index :: proc(dst: []u8, v: u32) {
	endian.unchecked_put_u32le(dst[0:4], v)
	dst = dst[4:]
	dst[0] = 1
}

bad_reslice_copy :: proc(dst: []u8, src: []u8, v: u32) {
	endian.unchecked_put_u32le(dst[0:4], v)
	dst = dst[4:]
	copy(dst, src)
}

bad_reslice_callee :: proc(dst: []u8, v: u32) -> int {
	endian.unchecked_put_u32le(dst[0:4], v)
	dst = dst[4:]
	n := read_slice_len(dst)
	return n
}

// 6. .OPAQUE unread map / [dynamic] / scalar ^T field: read, write, == comparison, non-zero init
OpaqueBox :: struct {
	tag:    i64,
	m:      map[string]i64,
	dynm:   [dynamic]map[string]i64,
	ro_dyn: [dynamic]i64,
	ptr:    ^i64,
}

bad_opaque_read_map :: proc(b: OpaqueBox) -> i64 {
	x := b.m
	return b.tag
}

bad_opaque_read_dyn :: proc(b: OpaqueBox) -> i64 {
	x := b.dynm
	return b.tag
}

bad_opaque_read_ptr :: proc(b: OpaqueBox) -> i64 {
	x := b.ptr
	return b.tag
}

bad_opaque_write_map :: proc(b: ^OpaqueBox) {
	b.m = nil
}

bad_opaque_write_ro_dyn :: proc(b: ^OpaqueBox, s: []i64) {
	b.ro_dyn = s
}

bad_opaque_write_ptr :: proc(b: ^OpaqueBox) {
	b.ptr = nil
}

bad_opaque_eq :: proc(a, b: OpaqueBox) -> bool {
	return a == b
}

bad_opaque_init_named :: proc() -> OpaqueBox {
	return OpaqueBox{ tag = 1, ptr = nil }
}

bad_opaque_init_map :: proc() -> OpaqueBox {
	return OpaqueBox{ tag = 1, m = nil }
}

bad_opaque_init_dyn :: proc() -> OpaqueBox {
	return OpaqueBox{ tag = 1, dynm = nil }
}

// 7. hoist_mut_expr unsupported transmute(...) (must fail closed, never lower to numeric cast)
bad_hoist_mut_transmute_i64 :: proc() -> i64 {
	acc: u64 = 0
	x := transmute(i64)mut_u64(&acc)
	return x
}

bad_hoist_mut_transmute_f64 :: proc() -> f64 {
	acc: u64 = 0
	x := transmute(f64)mut_u64(&acc)
	return x
}

// 8. for &w, i in p^: outer-local index shadow, body-decl index shadow, base-array alias, &w, return/break
bad_byref_outer_idx_shadow :: proc(p: ^[4]i64) {
	i: i64 = 0
	for &w, i in p^ {
		w += i
	}
	_ = i
}

bad_byref_body_idx_shadow :: proc(p: ^[4]i64) {
	for &w, i in p^ {
		i: i64 = 1
		w += i
	}
}

bad_byref_base_alias :: proc(p: ^[4]i64) {
	for &w, i in p^ {
		w += p[0]
	}
}

bad_byref_addr_elem :: proc(p: ^[4]i64) {
	for &w, i in p^ {
		mut_bump(&w)
	}
}

bad_byref_return :: proc(p: ^[4]i64) {
	for &w, i in p^ {
		w += i
		return
	}
}

bad_byref_break :: proc(p: ^[4]i64) {
	for &w, i in p^ {
		w += i
		break
	}
}

// 9. strings.fields_iterator(&s): 1-LHS decl, expression/return use (strictly 2-LHS decl/assign only)
bad_fields_iter_1lhs_decl :: proc(input: string) -> string {
	s := input
	tok := strings.fields_iterator(&s)
	return tok
}

bad_fields_iter_expr :: proc(input: string) -> int {
	s := input
	return len(strings.fields_iterator(&s))
}

bad_fields_iter_return :: proc(input: string) -> (string, bool) {
	s := input
	return strings.fields_iterator(&s)
}

// 10. Nested-block non-deferred delete(dyn) (if / switch) + top-level use-after-delete
bad_delete_dyn_in_if :: proc(flag: bool) -> int {
	v: [dynamic]i64
	append(&v, 1)
	if flag {
		delete(v)
	}
	return len(v)
}

bad_delete_dyn_in_switch :: proc(x: i64) -> int {
	v: [dynamic]i64
	append(&v, 1)
	switch x {
	case 0:
		delete(v)
	}
	return len(v)
}

bad_delete_dyn_use_after :: proc() -> int {
	v: [dynamic]i64
	append(&v, 1)
	delete(v)
	return len(v)
}

// 11. ^[dynamic]T aliasing, by-value [dynamic]T param, 3-arg ..slice spread, nullable slice spread
bad_dyn_two_mut_ptrs :: proc(a, b: ^[dynamic]i64) {
	append(a, 1)
	append(b, 2)
}

bad_dyn_by_value_param :: proc(v: [dynamic]i64) -> int {
	return len(v)
}

bad_dyn_spread_3arg :: proc(s: []i64) -> int {
	v: [dynamic]i64
	append(&v, 1, ..s)
	return len(v)
}

bad_dyn_spread_nullable :: proc(s: []i64) -> int {
	if s == nil {
		return 0
	}
	v: [dynamic]i64
	append(&v, ..s)
	return len(v)
}

// 12. size_of(...) non-scalar: struct, []u8, expr, multi-arg
bad_sizeof_struct :: proc() -> i64 {
	S :: size_of(PlainPair)
	return S
}

bad_sizeof_slice :: proc() -> i64 {
	S :: size_of([]u8)
	return S
}

bad_sizeof_expr :: proc() -> i64 {
	S :: size_of(1 + 2)
	return S
}

bad_sizeof_multi_arg :: proc() -> i64 {
	S :: size_of(u64, u32)
	return S
}

// 13. fmt.tprintf hostile formats: %s, {0:08x}, non-literal format, repeated call-expr arg
bad_tprintf_percent :: proc(s: string) -> string {
	return fmt.tprintf("%s", s)
}

bad_tprintf_bad_hex :: proc(x: u64) -> string {
	return fmt.tprintf("{0:08x}", x)
}

bad_tprintf_non_literal :: proc(f: string, s: string) -> string {
	return fmt.tprintf(f, s)
}

bad_tprintf_repeated_call :: proc(x: i64) -> string {
	return fmt.tprintf("{0}-{0}", pure_str(x))
}

// 14. cur_loop_post labeled continue (fail-closed) + positive for init; cond; post { continue }
bad_labeled_continue :: proc(n: i64) -> i64 {
	acc: i64 = 0
	outer: for i: i64 = 0; i < n; i += 1 {
		if i == 2 {
			continue outer
		}
		acc += i
	}
	return acc
}

good_for_post_continue :: proc(n: i64) -> i64 {
	acc: i64 = 0
	for i: i64 = 0; i < n; i += 1 {
		if i == 2 {
			continue
		}
		acc += i
	}
	return acc
}

// 15. Stage 28 guards: make([]T, n), delete(local_slice), Proc_Group, fixed-array arr[:] mut writeback
bad_make_dyn :: proc() -> int {
	v := make(map[i64]i64, 4)
	return len(v)
}

bad_make_bad_alloc :: proc(x: int) -> []u8 {
	return make([]u8, 4, x)
}

bad_make_opaque_elem :: proc() -> int {
	s := make([]OpaqueBox, 4)
	return len(s)
}

bad_delete_slice_in_if :: proc(flag: bool) -> int {
	out := make([]u8, 4)
	if flag {
		delete(out)
	}
	return len(out)
}

bad_delete_slice_use_after :: proc() -> []u8 {
	out := make([]u8, 4)
	delete(out)
	return out
}

bad_delete_slice_alias_return :: proc() -> []u8 {
	out := make([]u8, 4)
	alias := out
	delete(out)
	return alias
}

bad_delete_param_slice :: proc(s: []u8) -> int {
	delete(s)
	return 0
}

pg_i64_a :: proc(x: i64) -> i64 { return x + 1 }
pg_i64_b :: proc(x: i64) -> i64 { return x + 2 }
pg_ambig :: proc{pg_i64_a, pg_i64_b}

bad_proc_group_ambig :: proc(x: i64) -> i64 {
	return pg_ambig(x)
}

bad_proc_group_nomatch :: proc(x: bool) -> i64 {
	return pg_ambig(x)
}

mut_write_u8_slice :: proc(buf: []u8, v: u8) -> int {
	if len(buf) > 0 { buf[0] = v }
	return 1
}

bad_mut_fixed_partial_slice :: proc(v: u8) -> u8 {
	arr: [4]u8
	_ = mut_write_u8_slice(arr[:2], v)
	return arr[0]
}

bad_mut_fixed_alias :: proc() -> u8 {
	arr: [4]u8
	_ = mut_write_u8_slice(arr[:], arr[0])
	return arr[0]
}

// 16. Stage 28 fmt.aprintf %02d/%04d/%c fail-closed guards
bad_aprintf_percent_d :: proc(x: i64) -> string {
	return fmt.aprintf("%d", x)
}

bad_aprintf_percent_03d :: proc(x: i64) -> string {
	return fmt.aprintf("%03d", x)
}

bad_aprintf_mixed :: proc(x: i64, y: i64) -> string {
	return fmt.aprintf("%02d-{1}", x, y)
}

bad_aprintf_bad_char_type :: proc(x: i64) -> string {
	return fmt.aprintf("%c", x)
}

bad_aprintf_bad_pad_type :: proc(s: string) -> string {
	return fmt.aprintf("%02d", s)
}

bad_aprintf_bad_named_arg :: proc(x: i64) -> string {
	return fmt.aprintf("%02d", x, foo = context.allocator)
}

bad_aprintf_pos_alloc :: proc(x: i64) -> string {
	return fmt.aprintf("%02d", x, context.allocator)
}

bad_aprintf_char_int_lit :: proc() -> string {
	return fmt.aprintf("%c", 300)
}

// 17. Stage 28 Track 3 fail-closed guards: endian .Big, f32 ops, union #no_nil, slice.reinterpret, shadowed size_of
NoNilUnion :: union #no_nil {
	i64,
	f64,
}

bad_endian_put_big :: proc(v: i32) -> []u8 {
	b := make([]u8, 4)
	endian.put_i32(b, .Big, v)
	return b
}

bad_endian_get_big :: proc(b: []u8) -> (i32, bool) {
	return endian.get_i32(b, .Big)
}

bad_f32_arith :: proc(a, b: f32) -> f32 {
	return a + b
}

bad_f32_cmp :: proc(a, b: f32) -> bool {
	return a == b
}

bad_union_no_nil :: proc(v: i64) -> NoNilUnion {
	return v
}

bad_reinterpret_u16 :: proc(v: []f32) -> []u16 {
	return slice.reinterpret([]u16, v)
}

// 18. Stage 28 Track 4 guards: contains_rune, opaque rawptr/proc, expr size_of, recursive struct/proc, transmute(u64)
CallbackFn :: #type proc(x: i64) -> i64

HasOpaqueHandles :: struct {
	tag: i64,
	ptr: rawptr,
	cb:  CallbackFn,
}

PackedPair :: struct #packed {
	a: u8,
	b: i64,
}

RecNode :: struct {
	val:  i64,
	next: ^RecNode,
}

bad_contains_rune_dynamic :: proc(s: string, r: rune) -> bool {
	return strings.contains_rune(s, r)
}

bad_contains_rune_non_ascii :: proc(s: string) -> bool {
	return strings.contains_rune(s, '\u00e9')
}

bad_read_opaque_rawptr :: proc(h: HasOpaqueHandles) -> bool {
	return h.ptr != nil
}

bad_read_opaque_proc :: proc(h: HasOpaqueHandles) -> bool {
	return h.cb != nil
}

bad_expr_sizeof_packed :: proc() -> i64 {
	return size_of(PackedPair)
}

bad_expr_sizeof_opaque :: proc() -> i64 {
	return size_of(HasOpaqueHandles)
}

bad_expr_sizeof_slice :: proc() -> i64 {
	return size_of([]u8)
}

bad_mut_recursive_struct :: proc(n: ^RecNode) -> i64 {
	if n == nil { return 0 }
	if n.next != nil { n.val = 1 }
	return n.val
}

bad_construct_recursive_struct :: proc(n: ^RecNode) -> RecNode {
	if n != nil && n.next != nil { return RecNode{val = 1} }
	return RecNode{val = 0}
}

bad_mut_self_recursive :: proc(x: ^i64) -> i64 {
	if x == nil || x^ <= 0 { return 0 }
	x^ -= 1
	return bad_mut_self_recursive(x)
}

bad_transmute_i64_to_u64 :: proc(x: i64) -> u64 {
	return transmute(u64)x
}

BinRecNode :: struct {
	val:   i64,
	left:  ^BinRecNode,
	right: ^BinRecNode,
}

bad_multi_self_ref_struct :: proc(n: ^BinRecNode) -> i64 {
	if n == nil { return 0 }
	if n.left != nil { return n.left.val }
	if n.right != nil { return n.right.val }
	return n.val
}

bad_sizeof_shadowed :: proc(byte: i64) -> int {
	return size_of(byte)
}

bad_sizeof_callee_shadowed :: proc(size_of: i64) -> int {
	return size_of(i64)
}

bad_rec_ptr_mut_alias :: proc(s: ^RecNode, p: ^i64) -> i64 {
	if s == nil || p == nil { return 0 }
	if s.next != nil { p^ = 99 }
	return s.val
}

// 19. Stage 30 Track 1 fail-closed guards: acyclic read-only ^OtherStruct fields & local x := &e
InnerRo :: struct {
	v: i64,
}

OuterRo :: struct {
	tag:   i64,
	inner: ^InnerRo,
	items: []InnerRo,
}

CycA :: struct {
	b: ^CycB,
	x: i64,
}

CycB :: struct {
	a: ^CycA,
	y: i64,
}

HasRecPtrField :: struct {
	rec: ^RecNode,
	x:   i64,
}

bad_ro_ptr_cycle :: proc(a: ^CycA) -> i64 {
	if a == nil || a.b == nil || a.b.a == nil { return 0 }
	return a.b.a.x
}

bad_ro_ptr_to_rec :: proc(h: ^HasRecPtrField) -> i64 {
	if h == nil || h.rec == nil || h.rec.next == nil { return 0 }
	return h.rec.next.val
}

bad_ro_ptr_mut_alias :: proc(a: ^OuterRo, out: ^i64) -> i64 {
	if a == nil || a.inner == nil || out == nil { return 0 }
	out^ = a.inner.v
	return out^
}

bad_ro_ptr_mut_field :: proc(a: ^OuterRo) -> i64 {
	if a == nil || a.inner == nil { return 0 }
	x := a^
	x.tag = 9
	return x.inner.v
}

bad_ro_ptr_ptr_eq :: proc(a, b: ^OuterRo) -> bool {
	if a == nil || b == nil { return false }
	return a.inner == b.inner
}

bad_ro_ptr_struct_eq :: proc(a, b: ^OuterRo) -> bool {
	if a == nil || b == nil || a.inner == nil { return false }
	return a^ == b^
}

bad_ro_ptr_construct :: proc(a: ^OuterRo) -> i64 {
	if a == nil || a.inner == nil { return 0 }
	x := OuterRo{tag = 1}
	return x.tag + a.inner.v
}

bad_ro_ptr_sizeof :: proc(a: ^OuterRo) -> int {
	if a == nil || a.inner == nil { return 0 }
	if a.inner.v < 0 { return 0 }
	return size_of(OuterRo)
}

bad_ro_ptr_return :: proc(a: ^OuterRo) -> OuterRo {
	if a == nil || a.inner == nil { return {} }
	if a.inner.v < 0 { return {} }
	return a^
}

bad_ro_addr_non_decl :: proc(items: []InnerRo) -> i64 {
	if len(items) == 0 { return 0 }
	return (&items[0]).v
}

bad_ro_addr_mut_container :: proc() -> i64 {
	arr := [2]InnerRo{{1}, {2}}
	p := &arr[0]
	arr[0].v = 9
	return p.v
}

bad_ro_addr_slice_alias_mut :: proc(w: RoWrap) -> i64 {
	if len(w.elems[0].xs) == 0 { return 0 }
	s2 := w.elems[0].xs
	p := &w.elems[0]
	s2[0] = 99
	return p.xs[0]
}

bad_ro_addr_mut_elem :: proc(items: []InnerRo) -> i64 {
	if len(items) == 0 { return 0 }
	p := &items[0]
	p.v = 9
	return p.v
}

bad_ro_addr_escape_copy :: proc(items: []InnerRo) -> i64 {
	if len(items) == 0 { return 0 }
	p := &items[0]
	q := p
	return q.v
}

read_inner_ptr_helper :: proc(p: ^InnerRo) -> i64 {
	if p == nil { return 0 }
	return p.v
}

bad_ro_addr_escape_call :: proc(items: []InnerRo) -> i64 {
	if len(items) == 0 { return 0 }
	p := &items[0]
	return read_inner_ptr_helper(p)
}

bad_ro_addr_escape_ret :: proc(items: []InnerRo) -> ^InnerRo {
	if len(items) == 0 { return nil }
	p := &items[0]
	return p
}

bad_ro_addr_ptr_eq :: proc(items: []InnerRo) -> bool {
	if len(items) < 2 { return false }
	p := &items[0]
	q := &items[1]
	return p == q
}

bad_ro_addr_in_mut_proc :: proc(items: []InnerRo, out: ^i64) -> i64 {
	if len(items) == 0 || out == nil { return 0 }
	p := &items[0]
	out^ = p.v
	return out^
}

RoElemWithSlice :: struct {
	xs: []i64,
}

RoWrap :: struct {
	elems: [2]RoElemWithSlice,
}

RoSliceBox :: struct {
	s: []i64,
}

RoSketch :: struct {
	vals: []i64,
}

RoCol :: struct {
	sk: ^RoSketch,
}

mut_i64_slice_helper :: proc(s: []i64) {
	if len(s) > 0 { s[0] = 99 }
}

bad_ro_addr_ternary_alias_mut :: proc(w: RoWrap, c: bool) -> i64 {
	if len(w.elems[0].xs) == 0 { return 0 }
	p := &w.elems[0]
	s := c ? w.elems[0].xs : w.elems[0].xs
	s[0] = 99
	return p.xs[0]
}

bad_ro_addr_assign_alias_mut :: proc(w: RoWrap) -> i64 {
	if len(w.elems[0].xs) == 0 { return 0 }
	p := &w.elems[0]
	s: []i64
	s = w.elems[0].xs
	s[0] = 99
	return p.xs[0]
}

bad_ro_addr_complit_alias_mut :: proc(w: RoWrap) -> i64 {
	if len(w.elems[0].xs) == 0 { return 0 }
	p := &w.elems[0]
	b := RoSliceBox{s = w.elems[0].xs}
	b.s[0] = 99
	return p.xs[0]
}

bad_ro_addr_range_alias_mut :: proc(w: RoWrap) -> i64 {
	if len(w.elems[0].xs) == 0 { return 0 }
	p := &w.elems[0]
	for elem in w.elems {
		if len(elem.xs) > 0 { elem.xs[0] = 99 }
	}
	return p.xs[0]
}

bad_ro_ptr_single_slice_alias_mut :: proc(c: ^RoCol) -> i64 {
	if c == nil || c.sk == nil || len(c.sk.vals) == 0 { return 0 }
	s := c.sk.vals
	s[0] = 99
	return c.sk.vals[0]
}

bad_ro_ptr_dual_slice_alias_mut :: proc(c1, c2: ^RoCol) -> i64 {
	if c1 == nil || c1.sk == nil || len(c1.sk.vals) == 0 { return 0 }
	if c2 == nil || c2.sk == nil || len(c2.sk.vals) == 0 { return 0 }
	s := c1.sk.vals
	s[0] = 99
	return c2.sk.vals[0]
}

bad_ro_ptr_call_mut_slice :: proc(c: ^RoCol) -> i64 {
	if c == nil || c.sk == nil || len(c.sk.vals) == 0 { return 0 }
	s := c.sk.vals
	mut_i64_slice_helper(s)
	return c.sk.vals[0]
}

// 20. Stage 30 Track 2 guards: make([dynamic]T), clear(&dyn), [dynamic]T return, ^[dynamic]T[:], ro multi-ptr
bad_make_dyn_opaque :: proc() -> int {
	v := make([dynamic]OpaqueBox, 0, 4)
	return len(v)
}

bad_make_dyn_bad_alloc :: proc(x: int) -> [dynamic]u8 {
	return make([dynamic]u8, 0, 4, x)
}

bad_make_dyn_5args :: proc() -> [dynamic]u8 {
	return make([dynamic]u8, 0, 4, context.allocator, 1)
}

bad_make_dyn_u64_len :: proc(n: u64) -> [dynamic]u8 {
	return make([dynamic]u8, n)
}

bad_make_dyn_u64_cap :: proc(c: u64) -> int {
	v := make([dynamic]i64, 0, c)
	return len(v)
}

bad_make_dyn_bool_len :: proc() -> int {
	v := make([dynamic]u8, true)
	return len(v)
}

bad_make_dyn_cap_obs :: proc() -> int {
	v := make([dynamic]u8, 0, 4)
	return cap(v)
}

bad_dyn_alias_copy :: proc() -> [dynamic]u8 {
	a := make([dynamic]u8, 0, 4)
	b := a
	append(&a, 1)
	return b
}

bad_dyn_return_slice :: proc(s: []u8) -> [dynamic]u8 {
	return s
}

bad_dyn_return_field :: proc(x: ^RoDynBox) -> [dynamic]i64 {
	return x.vals
}

RoDynBox :: struct {
	vals:   [dynamic]i64,
	nested: [dynamic][]i64,
}

bad_clear_non_addr :: proc() -> int {
	v := make([dynamic]u8, 0, 4)
	clear(v)
	return len(v)
}

bad_clear_slice :: proc(s: []u8) -> int {
	clear(&s)
	return len(s)
}

bad_clear_param_ptr :: proc(dst: ^[dynamic]u8) {
	clear(dst)
}

bad_ptr_dyn_slice_store :: proc(dst: ^[dynamic]i64) -> i64 {
	s := dst[:]
	append(dst, 1)
	return len(s)
}

bad_multi_ptr_write :: proc(a, b: ^RoDynBox) -> bool {
	a.vals = make([dynamic]i64, 0, 2)
	return len(b.vals) == 0
}

bad_multi_ptr_slice_alias :: proc(a, b: ^RoDynBox) -> bool {
	s := a.vals
	s[0] = 1
	return len(b.vals) > 0
}

bad_multi_ptr_nested_mut :: proc(a, b: ^RoDynBox) -> bool {
	for sub in a.nested {
		sub[0] = 1
	}
	return len(b.vals) > 0
}

bad_multi_ptr_eq :: proc(a, b: ^RoDynBox) -> bool {
	return a == b
}

bad_multi_ptr_addr :: proc(a, b: ^RoDynBox) -> bool {
	p := &a.vals
	return p != nil && len(b.vals) == 0
}

bad_multi_ptr_call_escape :: proc(a, b: ^RoDynBox) -> bool {
	return len(a.vals) == 0 && touches_box(b)
}

touches_box :: proc(x: ^RoDynBox) -> bool {
	return x != nil
}

SliceBox :: struct {
	xs: []i64,
}

bad_ptr_dyn_nested_slice :: proc(dst: ^[dynamic]i64) -> i64 {
	s := dst[:][0:1]
	dst[0] = 99
	return s[0]
}

bad_ptr_dyn_ternary_slice :: proc(c: bool, dst: ^[dynamic]i64) -> i64 {
	s := c ? dst[:] : dst[:]
	dst[0] = 99
	return s[0]
}

bad_ptr_dyn_deref_slice :: proc(dst: ^[dynamic]i64) -> i64 {
	s := (dst^)[:]
	dst[0] = 99
	return s[0]
}

bad_ptr_dyn_return_nested_slice :: proc(dst: ^[dynamic]i64) -> []i64 {
	return dst[:][0:1]
}

bad_local_dyn_slice_view :: proc() -> i64 {
	cur := make([dynamic]i64, 2, 8)
	cur[0] = 42
	view := cur[:]
	cur[0] = 99
	return view[0]
}

bad_local_dyn_slice_struct_lit :: proc() -> i64 {
	cur := make([dynamic]i64, 2, 8)
	cur[0] = 42
	b := SliceBox{xs = cur[:]}
	cur[0] = 99
	return b.xs[0]
}

bad_multi_ret_dyn_alias :: proc() -> ([dynamic]i64, [dynamic]i64) {
	d := make([dynamic]i64, 2, 4)
	return d, d
}

bad_range_mut_dyn_clear :: proc() -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 10
	d[1] = 20
	sum: i64 = 0
	for x in d {
		clear(&d)
		sum += x
	}
	return sum
}

bad_range_mut_dyn_index :: proc() -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 10
	d[1] = 20
	sum: i64 = 0
	for x in d {
		d[1] = 99
		sum += x
	}
	return sum
}

bad_local_proc_shadow_clear :: proc() -> i64 {
	clear :: proc(x: ^[dynamic]i64) {}
	d := make([dynamic]i64, 2, 4)
	clear(&d)
	return i64(len(d))
}

bad_local_proc_shadow_make :: proc() -> i64 {
	make :: proc(x: i64) -> i64 { return x + 1 }
	return make(5)
}

// 21. Stage 30 Track 3 distinct guards: fmt.sbprintf, slice.sort, local dyn aliasing/range
bad_sbprintf_alias :: proc() -> string {
	b := strings.builder_make()
	fmt.sbprintf(&b, "{0}", strings.to_string(b))
	return strings.to_string(b)
}

bad_sbprintf_named :: proc(s: string) -> string {
	b := strings.builder_make()
	fmt.sbprintf(&b, "{0}", s, flush_newlines = true)
	return strings.to_string(b)
}

bad_sbprintf_value :: proc(s: string) -> string {
	b := strings.builder_make()
	return fmt.sbprintf(&b, "{0}", s)
}

bad_sbprintf_percent :: proc(s: string) -> string {
	b := strings.builder_make()
	fmt.sbprintf(&b, "%s", s)
	return strings.to_string(b)
}

bad_sbprintf_repeated_call :: proc(x: i64) -> string {
	b := strings.builder_make()
	fmt.sbprintf(&b, "{0}-{0}", pure_str(x))
	return strings.to_string(b)
}

bad_sbprintf_shadow_pkg :: proc(s: string) -> string {
	fmt := 1
	b := strings.builder_make()
	fmt.sbprintf(&b, "{0}", s)
	_ = fmt
	return strings.to_string(b)
}

bad_sort_f64 :: proc() -> int {
	v := make([dynamic]f64, 2)
	slice.sort(v[:])
	return len(v)
}

bad_sort_subslice :: proc() -> int {
	v := make([dynamic]u64, 4)
	slice.sort(v[1:])
	return len(v)
}

bad_sort_param :: proc(s: []u64) -> int {
	slice.sort(s)
	return len(s)
}

bad_sort_struct :: proc() -> int {
	v := make([dynamic]PlainPair, 2)
	slice.sort(v[:])
	return len(v)
}

bad_sort_alias_param :: proc(s: []i64) -> i64 {
	v := s
	slice.sort(v)
	return s[0]
}

bad_sort_fixed_arr_slice :: proc() -> i64 {
	a := [2]i64{2, 1}
	v := a[:]
	slice.sort(v)
	return a[0]
}

bad_sort_shadow_pkg :: proc() -> i64 {
	slice := 1
	v := make([dynamic]i64, 2)
	slice.sort(v[:])
	return i64(slice) + v[0]
}

bad_dyn_alias_nested_slice :: proc() -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 42
	w := d[:][0:1]
	d[0] = 99
	return w[0]
}

bad_dyn_alias_ternary_slice :: proc(c: bool) -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 42
	w := c ? d[:] : d[:]
	d[0] = 99
	return w[0]
}

bad_dyn_alias_return :: proc() -> []i64 {
	d := make([dynamic]i64, 2, 4)
	defer delete(d)
	return d[:]
}

bad_dyn_return_subslice :: proc() -> []i64 {
	d := make([dynamic]i64, 2, 4)
	return d[0:1]
}

bad_dyn_range_mut_sort :: proc() -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 20
	d[1] = 10
	sum: i64 = 0
	for x in d {
		slice.sort(d[:])
		sum += x
	}
	return sum
}

bad_dyn_range_mut_append :: proc() -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 10
	d[1] = 20
	sum: i64 = 0
	for x in d {
		append(&d, x)
		sum += x
	}
	return sum
}

bad_dyn_range_mut_ternary :: proc(c: bool) -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 10
	d[1] = 20
	sum: i64 = 0
	for x in (c ? d : d) {
		d[1] = 99
		sum += x
	}
	return sum
}

ret_two_dyn_helper :: proc(s: []i64) -> ([]i64, i64) {
	return s, i64(len(s))
}

bad_dyn_alias_multi_decl :: proc() -> i64 {
	d := make([dynamic]i64, 2, 4)
	d[0] = 42
	v, _ := ret_two_dyn_helper(d[:])
	d[0] = 99
	return v[0]
}

// 22. Stage 30 Track 4 fail-closed guards: overflow_add, raw_data, slice.equal, 2D/i64 heap arrays
bad_raw_data_eq_scalar :: proc(a, b: []i64) -> bool {
	return raw_data(a) == raw_data(b)
}

bad_raw_data_lt_sep :: proc(a, b: []i64) -> bool {
	return raw_data(a) < raw_data(b)
}

bad_raw_data_u8_sep :: proc(a, b: []u8) -> bool {
	return raw_data(a) == raw_data(b)
}

bad_slice_equal_scalar :: proc(a, b: []i64) -> bool {
	return slice.equal(a, b)
}

bad_slice_equal_u8_sep :: proc(a, b: []u8, dummy: ^i64) -> bool {
	dummy^ = 0
	return slice.equal(a, b)
}

bad_overflow_add_i32 :: proc(a, b: i32) -> (i32, bool) {
	return intrinsics.overflow_add(a, b)
}

bad_heap_3d_arr_sep :: proc(a: ^[2][2][2]i8, b: ^[2][2][2]i8) -> i8 {
	a[0][0][0] = 1
	return b[0][0][0]
}

bad_heap_2d_i64_sep :: proc(a: ^[2][2]i64, b: ^[2][2]i64) -> i64 {
	a[0][0] = 1
	return b[0][0]
}

bad_multi_arr_ptr_scalar :: proc(ed: ^[8][8]i8, deg: ^[8]int) -> int {
	ed[0][1] = 1
	deg[0] += 1
	return deg[0]
}

bad_mut_nullable_i64_slice_sep :: proc(a, b: []i64) -> bool {
	if raw_data(a) == raw_data(b) { return true }
	a[0] = 1
	return slice.equal(a, b)
}

bad_heap_2d_arr_row_escape_sep :: proc(m: ^[8][8]i8) -> i8 {
	row := m[0]
	m[0][0] = 99
	return row[0]
}

bad_raw_data_shadowed_sep :: proc(a, b: []i64) -> bool {
	raw_data :: proc(x: []i64) -> rawptr {
		return nil
	}
	return raw_data(a) == raw_data(b)
}

bad_strings_split_bad_alloc :: proc(s: string, x: int) -> int {
	parts := strings.split(s, ".", x)
	return len(parts)
}

bad_local_const_bad_shift :: proc() -> i64 {
	A :: 64
	B :: 1 << A
	return B
}

bad_strings_split_empty_sep :: proc(s: string) -> []string {
	return strings.split(s, "")
}

bad_strings_split_runtime_sep :: proc(s, sep: string) -> []string {
	return strings.split(s, sep)
}

bad_strings_split_shadow_pkg :: proc(strings: i64, s: string) -> []string {
	return strings.split(s, ".")
}

WrapDyn :: struct {
	buf: [dynamic]u8,
}

bad_dyn_return_wrap_copy :: proc(x: WrapDyn) -> []u8 {
	w := x
	return w.buf[:]
}

bad_dyn_return_wrap_if_assign :: proc(x: WrapDyn, cond: bool) -> []u8 {
	w: WrapDyn
	if cond {
		w = x
	}
	return w.buf[:]
}
