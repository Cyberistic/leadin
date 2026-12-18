package neg_guards

import "core:encoding/endian"
import "core:fmt"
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
